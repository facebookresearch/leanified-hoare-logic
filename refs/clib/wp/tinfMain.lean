set_option linter.unusedVariables false

open LHL.Bench.ClibMain

namespace TinfP

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- `t->symbols[j]` as the code reads it (`unsigned short`). -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.Huff.symbol (t : Huff) (j : Nat) : Int :=
  BV.norm 16 (t.symbols.getD j 0)

/-- `t->max_sym`, the signed value of its 32-bit pattern. -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.Huff.maxSymValue (t : Huff) : Int := sint32 t.maxSym

/-- The arrays have their C lengths: the record fills a 305-cell block. -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.Huff.WellSized (t : Huff) : Prop :=
  t.counts.length = 16 ∧ t.symbols.length = 288

/-- The memory a block step ends with. -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.BlockStep.contents : BlockStep → List Int
  | .done _ contents => contents
  | .next contents => contents

def _root_.LHL.Bench.Clib.Zlib.ZlibFormat.decodeDeflate (payload : List Int) : Option (List Int) := do
  let bytes ← ZlibFormat.bytesOfInts payload
  let plain ← ZlibFormat.decodeDeflateBytes bytes
  pure (plain.map Int.ofNat)

theorem _root_.LHL.Bench.Clib.Zlib.ZlibFormat.encodedByteString {encoded plain : List Int}
    (decoded : ZlibFormat.Decodes encoded plain) :
    ∀ value ∈ encoded, 0 ≤ value ∧ value < 256 := by
  intro value member
  by_cases allBytes : encoded.all ZlibFormat.byteOk
  · have valid := List.all_eq_true.mp allBytes value member
    simpa [ZlibFormat.byteOk] using valid
  · simp [ZlibFormat.Decodes, ZlibFormat.decode, ZlibFormat.bytesOfInts, allBytes] at decoded

theorem _root_.LHL.Bench.Clib.Zlib.ZlibFormat.adlerSums_cons (initial : Nat × Nat) (byte : Nat)
    (bytes : List Nat) :
    ZlibFormat.adlerSums initial (byte :: bytes) =
      ZlibFormat.adlerSums (ZlibFormat.adlerStep initial byte) bytes := rfl

theorem _root_.LHL.Bench.Clib.Zlib.ZlibFormat.adlerSums_append (initial : Nat × Nat)
    (left right : List Nat) :
    ZlibFormat.adlerSums initial (left ++ right) =
      ZlibFormat.adlerSums (ZlibFormat.adlerSums initial left) right := by
  simp [ZlibFormat.adlerSums, List.foldl_append]

@[simp] theorem upd_apply' {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (b : α) :
    upd f a v b = if b = a then v else f b := rfl

section BVL
variable {w : Nat} {a b v : Int}

theorem bv_norm (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal
theorem bv_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]
theorem bv_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_sub]
theorem bv_mul (w : Nat) (a b : Int) : BV.binaryTotal w .mul a b = (a * b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_mul]
theorem bv_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_and]
theorem bv_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]
theorem bv_shl (w : Nat) (a b : Int) :
    BV.binaryTotal w .shl a b = a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_shl]
theorem bv_lshr (w : Nat) (a b : Int) :
    BV.binaryTotal w .lshr a b = a % 2 ^ w / 2 ^ (b % 2 ^ w).toNat := by
  simp only [BV.binaryTotal, Lib.bvBinop_lshr]
theorem bv_urem (w : Nat) (a b : Int) :
    BV.binaryTotal w .urem a b = if b % 2 ^ w = 0 then 0 else a % 2 ^ w % (b % 2 ^ w) := by
  simp only [BV.binaryTotal, Lib.bvBinop_urem]; by_cases h : b % 2 ^ w = 0 <;> simp [h]
theorem bv_udiv (w : Nat) (a b : Int) :
    BV.binaryTotal w .udiv a b = if b % 2 ^ w = 0 then 0 else a % 2 ^ w / (b % 2 ^ w) := by
  simp only [BV.binaryTotal, Lib.bvBinop_udiv]; by_cases h : b % 2 ^ w = 0 <;> simp [h]
theorem bv_not (w : Nat) (a : Int) : BV.unary w .not a = 2 ^ w - 1 - a % 2 ^ w := Lib.bvUnop_not
theorem bv_eq (w : Nat) (a b : Int) :
    BV.relation w .eq a b = decide (a % 2 ^ w = b % 2 ^ w) := Lib.bvCmp_eq
theorem bv_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := Lib.bvCmp_ult
theorem bv_ule (w : Nat) (a b : Int) :
    BV.relation w .ule a b = decide (a % 2 ^ w ≤ b % 2 ^ w) := Lib.bvCmp_ule
theorem bv_slt (w : Nat) (a b : Int) :
    BV.relation w .slt a b = decide (a.bmod (2 ^ w) < b.bmod (2 ^ w)) := Lib.bvCmp_slt
theorem bv_sle (w : Nat) (a b : Int) :
    BV.relation w .sle a b = decide (a.bmod (2 ^ w) ≤ b.bmod (2 ^ w)) := Lib.bvCmp_sle

theorem norm_of_range {w : Nat} {v : Int} (lo : 0 ≤ v) (hi : v < 2 ^ w) : BV.norm w v = v := by
  rw [bv_norm]; exact Int.emod_eq_of_lt lo hi
theorem norm_nonneg (w : Nat) (v : Int) : 0 ≤ BV.norm w v := Lib.val_nonneg _
theorem norm_lt (w : Nat) (v : Int) : BV.norm w v < 2 ^ w := Lib.val_lt _
theorem apply_range {w : Nat} {op : BvBinOp} {a b r : Int} (h : BvBinOp.apply w op a b = .ok r) :
    0 ≤ r ∧ r < 2 ^ w := by
  cases op <;> simp only [BvBinOp.apply] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨Lib.val_nonneg _, Lib.val_lt _⟩
theorem binaryTotal_nonneg (w : Nat) (op : BvBinOp) (a b : Int) : 0 ≤ BV.binaryTotal w op a b := by
  unfold BV.binaryTotal; split
  · exact (apply_range ‹_›).1
  · exact Int.le_refl 0
theorem and_le_right (w : Nat) (a b : Int) : BV.binaryTotal w .and a b ≤ b % 2 ^ w := by
  rw [bv_and]
  have h0 : 0 ≤ b % 2 ^ w := Int.emod_nonneg _ (by have := Lib.two_pow_pos w; omega)
  have : ((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat) ≤ (b % 2 ^ w).toNat := Nat.and_le_right
  omega

theorem nat_or_disjoint {k : Nat} {a c : Nat} (ha : a < 2 ^ k) : c * 2 ^ k ||| a = c * 2 ^ k + a := by
  rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt ha c).symm

theorem bv_or_disjoint {w k : Nat} {a c : Int} (ha0 : 0 ≤ a) (ha : a < 2 ^ k) (hc0 : 0 ≤ c)
    (hsum : c * 2 ^ k + a < 2 ^ w) :
    BV.binaryTotal w .or (c * 2 ^ k) a = c * 2 ^ k + a := by
  have hp : (0 : Int) < 2 ^ k := Lib.two_pow_pos k
  have hm : 0 ≤ c * 2 ^ k := Int.mul_nonneg hc0 (Int.le_of_lt hp)
  rw [bv_or, Int.emod_eq_of_lt hm (by omega), Int.emod_eq_of_lt ha0 (by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
  have e : ((n : Int) * 2 ^ k) = ((n * 2 ^ k : Nat) : Int) := by push_cast; rfl
  rw [e, Int.toNat_natCast, Int.toNat_natCast, nat_or_disjoint (by exact_mod_cast ha)]
  push_cast; rfl

theorem bv_or_disjoint' {w k : Nat} {a c : Int} (ha0 : 0 ≤ a) (ha : a < 2 ^ k) (hc0 : 0 ≤ c)
    (hsum : c * 2 ^ k + a < 2 ^ w) :
    BV.binaryTotal w .or a (c * 2 ^ k) = c * 2 ^ k + a := by
  rw [← bv_or_disjoint ha0 ha hc0 hsum, bv_or, bv_or, Nat.or_comm]

end BVL

/-- Fixed-width facts on values: the operations as `Int` formulas, then `omega`. -/
macro "bv_omega" : tactic => `(tactic| first
  | (apply norm_of_range <;> first | assumption | omega | exact_mod_cast ‹_› |
      (simp only [Int.natCast_pow, Int.cast_ofNat_Int] at *; omega) | exact Int.natCast_nonneg _)
  | (simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
      bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
      sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
      Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
     repeat' split
     all_goals omega))

/-- `h'` follows `h`: same source end and destination bounds, source pointer and
`dest` moved forward, still sane. -/
def HdrAdvance (h h' : Hdr) : Prop :=
  h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧
    h'.destStart = h.destStart ∧ h'.destEnd = h.destEnd ∧ h.dest ≤ h'.dest ∧ HdrSane h'

/-- `contents'` follows `contents` by steps of the inflater on the data at `d`:
the header advanced, and below `d` (where the caller's data lie: the static
tables, the source, the destination) only the destination cells between the old
and the new `dest` changed. Above `d` lie the data structure and the arena's
scratch cells, which the steps may change. Only actual cells (`0 ≤ address`)
count: `cell` reads a negative address as cell 0, which a step writing cell 0
(`d = 0`, or `dest = 0`) would change. -/
def Advance (d : Int) (contents contents' : List Int) : Prop :=
  contents'.length = contents.length ∧ HdrAdvance (hdrOf contents d) (hdrOf contents' d) ∧
    ∀ address : Int, 0 ≤ address → address < d →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf contents' d).dest) →
      cell contents' address = cell contents address

/-- Bit `i` of the source as a stream: the bits of each byte, least significant
first, then zeros. -/
def vbit (src : List Int) (i : Nat) : Nat :=
  if i < 8 * src.length then (src.getD (i / 8) 0).toNat / 2 ^ (i % 8) % 2 else 0

/-- The `num` bits from `pos`, the first one least significant. -/
def vbitsVal (src : List Int) (pos num : Nat) : Nat :=
  ((List.range num).map fun i => vbit src (pos + i) * 2 ^ i).sum

/-- The header has consumed the first `pos` bits of the source `src` stored at
`srcBase`. -/
def ReaderAt (srcBase : Int) (src : List Int) (h : Hdr) (pos : Nat) : Prop :=
  h.sourceEnd = srcBase + src.length ∧ 0 ≤ h.bitcount ∧ h.bitcount ≤ 7 ∧
    (pos + h.bitcount.toNat) % 8 = 0 ∧
    h.source = srcBase + min ((pos + h.bitcount.toNat) / 8) src.length ∧
    h.overflow = (if src.length < (pos + h.bitcount.toNat) / 8 then 1 else 0) ∧
    h.tag = vbitsVal src pos h.bitcount.toNat

/-- `bits` (what `ZlibFormat` reads) is a prefix of the source's bit stream. -/
def BitsAgree (src : List Int) (bits : List Nat) : Prop :=
  bits.length ≤ 8 * src.length ∧ ∀ i, i < bits.length → bits.getD i 0 = vbit src i

/-- Number of symbols of code length `l`. -/
def countOf (L : List Nat) (l : Nat) : Nat := (L.filter (· == l)).length

/-- Number of symbols with a code. -/
def numCodes (L : List Nat) : Nat := (L.filter (· != 0)).length

/-- The symbols of code length `w`, in order. -/
def symsOfLength (L : List Nat) (w : Nat) : List Nat :=
  (List.range L.length).filter fun i => L.getD i 0 == w

/-- The symbols with a code, by code length, then by symbol: the order of
`t->symbols` (tinflate.c:159-164). -/
def sortedSyms (L : List Nat) : List Nat :=
  (List.range 15).flatMap fun l => symsOfLength L (l + 1)

/-- The largest symbol with a code, `-1` when none has. -/
def maxSymOf (L : List Nat) : Int :=
  (((List.range L.length).filter fun i => L.getD i 0 != 0).getLast?.map Int.ofNat).getD (-1)

/-- tinf's `available` after length `l` (tinflate.c:136-147), `none` once a length
had more codes than available. -/
def buildAvail (L : List Nat) : Nat → Option Int
  | 0 => some 1
  | l + 1 => do
      let available ← buildAvail L l
      let used : Int := if l = 0 then 0 else countOf L l
      if available < used then none else some (2 * (available - used))

/-- `tinf_build_tree` accepts the lengths `L` (all at most 15): no length
over-subscribed, and every code used unless there is a single one, of length 1. -/
def BuildOk (L : List Nat) : Prop :=
  ∃ available, buildAvail L 16 = some available ∧
    ¬ (1 < numCodes L ∧ 0 < available) ∧ ¬ (numCodes L = 1 ∧ countOf L 1 ≠ 1)

/-- The tree `t` holds what `tinf_build_tree` builds from `L` that decoding
reads: the counts (with the single-code case turned into two codes of length 1)
and the symbols in code order. -/
def TreeShape (L : List Nat) (t : Huff) : Prop :=
  (∀ l, 1 ≤ l → l ≤ 15 → t.count l = if numCodes L = 1 ∧ l = 1 then 2 else (countOf L l : Int)) ∧
    ∀ j, j < numCodes L → t.symbol j = ((sortedSyms L).getD j 0 : Int)

/-- `tinf_decode_symbol` on the bit stream `bit` from `pos`, with plain integers:
the symbol and the position after, `none` where the code faults. -/
def tinfDecodeLoop (t : Huff) (bit : Nat → Nat) : Nat → Int → Int → Nat → Nat → Option (Int × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, base, offs, len, pos =>
      if 15 < len then none
      else
        let offs' := 2 * offs + bit pos
        if offs' < t.count len then
          if 0 ≤ base + offs' ∧ base + offs' < 288 then some (t.symbol (base + offs').toNat, pos + 1)
          else none
        else tinfDecodeLoop t bit fuel (base + t.count len) (offs' - t.count len) (len + 1) (pos + 1)

def tinfDecode (t : Huff) (bit : Nat → Nat) (pos : Nat) : Option (Int × Nat) :=
  tinfDecodeLoop t bit 16 0 0 1 pos

/-- The literal/length and distance trees of a block hold the codes of `Llit`
and `Ldist`, as `ZlibFormat` reads them (both non-empty), and their `max_sym`
lets every symbol `ZlibFormat` accepts through. -/
def BlockTrees (lt dt : Huff) (Llit Ldist : List Nat) : Prop :=
  TreeShape Llit lt ∧ BuildOk Llit ∧ (∀ v ∈ Llit, v ≤ 15) ∧ Llit.length ≤ 288 ∧
    (∀ s, s ≤ 285 → Llit.getD s 0 ≠ 0 → (s : Int) ≤ lt.maxSymValue) ∧
    TreeShape Ldist dt ∧ BuildOk Ldist ∧ (∀ v ∈ Ldist, v ≤ 15) ∧ Ldist.length ≤ 288 ∧
    (∀ s, s < 30 → Ldist.getD s 0 ≠ 0 → (s : Int) ≤ dt.maxSymValue) ∧
    dt.maxSymValue ≠ -1

/-- The fixed parameters of one call of `tinf_uncompress`. -/
structure InflateEnv where
  /-- `struct tinf_data d`, at the caller's `heap_top`. -/
  d : Int
  srcBase : Int
  src : List Int
  destBase : Int
  cap : Int
  /-- The memory right after the header is initialised (tinflate.c:572). -/
  start : List Int

/-- The parameters are those of a call the zlib wrapper makes: the source and
the destination owned, apart, below the data structure, which fits in memory;
the source a byte string; the static tables in place; the header initialised. -/
def EnvOk (e : InflateEnv) : Prop :=
  ByteString e.src ∧ 0 ≤ e.cap ∧ e.cap < 4294967296 ∧
    StaticMemory.firstFree ≤ e.srcBase ∧ e.srcBase + e.src.length ≤ e.d ∧
    StaticMemory.firstFree ≤ e.destBase ∧ e.destBase + e.cap ≤ e.d ∧
    Disjoint e.srcBase e.src.length e.destBase e.cap ∧
    e.d + Data.size ≤ e.start.length ∧
    slice e.start e.srcBase e.src.length = e.src ∧ StaticTables e.start ∧
    hdrOf e.start e.d =
      { source := e.srcBase, sourceEnd := e.srcBase + e.src.length, tag := 0, bitcount := 0,
        overflow := 0, destStart := e.destBase, dest := e.destBase, destEnd := e.destBase + e.cap }

/-- The reader of the data in `contents` has consumed `pos` bits of the source,
and the destination holds the bytes `out` before `dest`. -/
def Tracks (e : InflateEnv) (contents : List Int) (pos : Nat) (out : List Int) : Prop :=
  ReaderAt e.srcBase e.src (hdrOf contents e.d) pos ∧ ByteString out ∧
    (hdrOf contents e.d).dest = e.destBase + out.length ∧ slice contents e.destBase out.length = out

/-- What a pass of `tinf_inflate_block_data`'s loop owes `ZlibFormat`'s decoding of
the block from where the pass starts, `fuel` passes left, ending with the
output `outF` and the reader `rF`: a return of `TINF_OK` where `ZlibFormat`
ends, `TINF_BUF_ERROR` when `ZlibFormat`'s output does not fit, or the next pass
from a point from which `ZlibFormat` decodes the same. -/
def StepAgrees (e : InflateEnv) (Llit Ldist bits : List Nat) (fuel : Nat) (outF : List Nat)
    (rF : ZlibFormat.Reader) : BlockStep → Prop
  | .done result final =>
      (result = TINF_OK ∧ Tracks e final rF.pos (outF.map Int.ofNat)) ∨
        (result = TINF_BUF_ERROR ∧ e.cap < outF.length)
  | .next final =>
      ∃ (pos : Nat) (out : List Int), Tracks e final pos out ∧
        ZlibFormat.decodeCompressed Llit Ldist fuel ⟨bits, pos⟩ (out.map Int.toNat) = some (outF, rF)

/-- `ZlibFormat`'s reader over the first `k` bytes of the source. -/
def formatBits (src : List Int) (k : Nat) : List Nat :=
  ZlibFormat.bitsOfBytes ((src.take k).map Int.toNat)

/-- The block of type `blockType` as `ZlibFormat.decodeBlocks` decodes it, the
three header bits read: its output and the reader after. -/
def formatBlockOf (blockType : Nat) (reader : ZlibFormat.Reader) (output : List Nat) :
    Option (List Nat × ZlibFormat.Reader) :=
  if blockType = 0 then ZlibFormat.decodeStored reader output
  else if blockType = 1 then
    ZlibFormat.decodeCompressed ZlibFormat.fixedLiteralLengths ZlibFormat.fixedDistanceLengths
      (reader.bits.length + 1) reader output
  else if blockType = 2 then do
    let (literal, distance, afterTrees) ← ZlibFormat.readDynamicTrees reader
    ZlibFormat.decodeCompressed literal distance (afterTrees.bits.length + 1) afterTrees output
  else none

end TinfP
namespace TinfP.Support
namespace Support_WriteBlockLength_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem writeBlock_length {contents cells : List Int} {base : Int} (nonneg : 0 ≤ base)
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

end Support_WriteBlockLength_
export Support_WriteBlockLength_ (writeBlock_length)
end TinfP.Support
namespace TinfP.Support
namespace Support_AdvanceTrans_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem advance_trans {d : Int} {first second third : List Int} (left : Advance d first second)
    (right : Advance d second third) :
    Advance d first third := by
  obtain ⟨len1, ⟨se1, src1, ds1, de1, dst1, _⟩, frame1⟩ := left
  obtain ⟨len2, ⟨se2, src2, ds2, de2, dst2, sane2⟩, frame2⟩ := right
  refine ⟨len2.trans len1, ⟨se2.trans se1, Int.le_trans src1 src2, ds2.trans ds1, de2.trans de1,
    Int.le_trans dst1 dst2, sane2⟩, ?_⟩
  intro address nonneg below outside
  rw [frame2 address nonneg below (by omega), frame1 address nonneg below (by omega)]

end Support_AdvanceTrans_
export Support_AdvanceTrans_ (advance_trans)
end TinfP.Support
namespace TinfP.Support
namespace Support_AgreeBelowSlice_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem agreeBelow_slice {left right : List Int} {bound base length : Int}
    (agree : AgreeBelow left right bound) (nonneg : 0 ≤ base) (below : base + length ≤ bound) :
    slice left base length = slice right base length ∧
      ∀ address : Int, 0 ≤ address → address < bound → cell left address = cell right address := by
  obtain ⟨sameLength, sameCells⟩ := agree
  refine ⟨?_, ?_⟩
  · unfold slice
    apply List.ext_getElem
    · simp [sameLength]
    · intro index leftBound rightBound
      simp only [List.getElem_take, List.getElem_drop]
      have inLeft : base.toNat + index < left.length := by
        simp at leftBound; omega
      have inRight : base.toNat + index < right.length := by omega
      have key := sameCells (base.toNat + index) (by simp at leftBound; omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inLeft,
        List.getElem?_eq_getElem inRight] using key
  · intro address nonnegAddress belowAddress
    unfold cell
    exact sameCells address.toNat (by omega)

end Support_AgreeBelowSlice_
export Support_AgreeBelowSlice_ (agreeBelow_slice)
end TinfP.Support
namespace TinfP.Support
namespace Support_CellWriteBlockInside_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem cell_writeBlock_inside {contents cells : List Int} {base : Int} {index : Nat}
    (nonneg : 0 ≤ base) (fits : base.toNat + cells.length ≤ contents.length)
    (inside : index < cells.length) :
    cell (writeBlock contents base cells) (base + index) = cells.getD index 0 := by
  have hto : (base + (index : Int)).toNat = base.toNat + index := by omega
  have htake : (contents.take base.toNat).length = base.toNat := by
    rw [List.length_take]; omega
  unfold cell writeBlock
  rw [hto, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), htake, Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]

end Support_CellWriteBlockInside_
export Support_CellWriteBlockInside_ (cell_writeBlock_inside)
end TinfP.Support
namespace TinfP.Support
namespace Support_CellWriteBlockOutside_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem cell_writeBlock_outside {contents cells : List Int} {base address : Int}
    (nonneg : 0 ≤ base) (fits : base.toNat + cells.length ≤ contents.length)
    (addressNonneg : 0 ≤ address) (outside : address < base ∨ base + cells.length ≤ address) :
    cell (writeBlock contents base cells) address = cell contents address := by
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le addressNonneg
  simp only [cell, writeBlock, Int.toNat_natCast] at *
  simp only [List.getD_eq_getElem?_getD]
  rcases outside with h | h
  · have ha : a < b := by omega
    rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt ha]
  · have ha : b + cells.length ≤ a := by omega
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    simp only [List.length_append, List.length_take]
    congr 2
    omega

end Support_CellWriteBlockOutside_
export Support_CellWriteBlockOutside_ (cell_writeBlock_outside)
end TinfP.Support
namespace TinfP.Support
namespace Support_DataOkAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

set_option maxRecDepth 10000 in
theorem image_length : (StaticMemory.image.length : Int) = StaticMemory.firstFree := by
  decide

end Support_DataOkAdvance_
end TinfP.Support
namespace TinfP.Support
namespace Support_HdrOfPutHdr_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem hdrOf_putHdr {contents : List Int} {d : Int} {h : Hdr} (nonneg : 0 ≤ d)
    (fits : d + hdrCells ≤ contents.length) :
    hdrOf (putHdr contents d h) d = h := by
  have hlen : (contents.take d.toNat).length = d.toNat := by
    simp only [List.length_take]; unfold hdrCells at fits; omega
  have hs : slice (putHdr contents d h) d hdrCells = h.cells := by
    unfold slice putHdr writeBlock
    rw [List.append_assoc, List.drop_left' hlen, show hdrCells.toNat = h.cells.length from rfl,
      List.take_left' rfl]
  unfold hdrOf
  rw [hs]
  rfl

end Support_HdrOfPutHdr_
export Support_HdrOfPutHdr_ (hdrOf_putHdr)
end TinfP.Support
namespace TinfP.Support
namespace Support_PutHdrHdrOf_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_PutHdrHdrOf_
end TinfP.Support
namespace TinfP.Support
namespace Support_PutTreeTreeOf_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem ofCells_cells_of_length {s : List Int} (len : s.length = 305) :
    (Huff.ofCells s).cells = s := by
  unfold Huff.ofCells Huff.cells
  have hfront : s.take 16 ++ (s.drop 16).take 288 = s.take 304 := (List.take_add ..).symm
  have hback : s.drop 304 = [s.getD 304 0] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 304 < s.length by omega)]
  rw [hfront, ← hback, List.take_append_drop]

theorem ofCells_wellSized {s : List Int} (len : s.length = 305) :
    (Huff.ofCells s).WellSized := by
  unfold Huff.ofCells Huff.WellSized
  simp; omega

theorem putTree_treeOf {contents : List Int} {t : Int} (nonneg : 0 ≤ t)
    (fits : t + Tree.size ≤ contents.length) :
    putTree contents t (treeOf contents t) = contents ∧ (treeOf contents t).WellSized := by
  have size : Tree.size = 305 := rfl
  have len : (slice contents t Tree.size).length = 305 := by
    unfold slice; simp [size]; omega
  refine ⟨?_, ofCells_wellSized len⟩
  unfold putTree treeOf
  rw [ofCells_cells_of_length len]
  unfold writeBlock
  rw [len]
  unfold slice
  rw [size, List.append_assoc, show Int.toNat 305 = 305 from rfl, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

end Support_PutTreeTreeOf_
export Support_PutTreeTreeOf_ (putTree_treeOf)
end TinfP.Support
namespace TinfP.Support
namespace Support_SliceWriteBlockApart_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem slice_writeBlock_apart {contents cells : List Int} {base start length : Int}
    (nonneg : 0 ≤ base) (fits : base.toNat + cells.length ≤ contents.length) (startNonneg : 0 ≤ start)
    (apart : Disjoint base cells.length start length) :
    slice (writeBlock contents base cells) start length = slice contents start length := by
  unfold slice writeBlock
  have hlen : (contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)).length
      = contents.length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, hlen]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop] at h1 h2
    unfold Disjoint at apart
    have hi : i < length.toNat := by omega
    have houts : start.toNat + i < base.toNat ∨ base.toNat + cells.length ≤ start.toNat + i := by
      omega
    rcases houts with hlt | hge
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      congr 1
      simp only [List.length_append, List.length_take]
      omega

end Support_SliceWriteBlockApart_
export Support_SliceWriteBlockApart_ (slice_writeBlock_apart)
end TinfP.Support
namespace TinfP.Support
namespace Support_SliceWriteBlockSelf_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem slice_writeBlock_self {contents cells : List Int} {base : Int} (nonneg : 0 ≤ base)
    (fits : base.toNat + cells.length ≤ contents.length) :
    slice (writeBlock contents base cells) base cells.length = cells := by
  unfold slice writeBlock
  have hlen : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]
    omega
  rw [List.append_assoc, List.drop_left' hlen, Int.toNat_natCast, List.take_left' rfl]

end Support_SliceWriteBlockSelf_
export Support_SliceWriteBlockSelf_ (slice_writeBlock_self)
end TinfP.Support
namespace TinfP.Support
namespace Support_TreeOfPutTree_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_TreeOfPutTree_
end TinfP.Support
namespace TinfP.Support
namespace Support_WriteBlockComm_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem writeBlock_length' {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp [List.length_append, List.length_take, List.length_drop]
  omega

end Support_WriteBlockComm_
end TinfP.Support
namespace TinfP.Support
namespace Support_WriteBlockSet_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem writeBlock_set {contents cells : List Int} {base : Int} {index : Nat} {value : Int}
    (nonneg : 0 ≤ base) (inside : index < cells.length)
    (fits : base.toNat + cells.length ≤ contents.length) :
    writeBlock contents base (cells.set index value) =
      setCell (writeBlock contents base cells) (base + index) value := by
  have hidx : (base + (index : Int)).toNat = base.toNat + index := by omega
  have htake : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  unfold writeBlock setCell
  rw [hidx, List.length_set, List.append_assoc, List.append_assoc,
    List.set_append_right _ _ (by omega), htake, Nat.add_sub_cancel_left,
    List.set_append_left _ _ inside]

end Support_WriteBlockSet_
export Support_WriteBlockSet_ (writeBlock_set)
end TinfP.Support
namespace TinfP.Support
namespace Support_WriteBlockWriteBlock_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_WriteBlockWriteBlock_
end TinfP.Support
namespace TinfP.Facts
namespace Facts_RefillM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm32_self {x : Int} (h0 : 0 ≤ x) (h1 : x < 4294967296) :
    BV.norm 32 x = x := by
  bv_omega

theorem add8 {b : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) :
    BV.binaryTotal 32 .add (BV.norm 32 b) 8 = b + 8 := by
  bv_omega

theorem slt_iff {b n : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) (n0 : 0 ≤ n) (n1 : n ≤ 25) :
    BV.relation 32 .slt (BV.norm 32 b) n = decide (b < n) := by
  bv_omega

/-- One pass from `bitcount ≤ 24`: eight more bits, the source pointer moved
forward by at most one inside the source, the writer untouched. -/
theorem refillStepM_facts (contents : List Int) (h : Hdr)
    (b0 : 0 ≤ h.bitcount) (b1 : h.bitcount ≤ 24) (src : h.source ≤ h.sourceEnd) :
    let h' := refillStepM contents h
    h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧ h'.source ≤ h'.sourceEnd ∧
      h'.bitcount = h.bitcount + 8 ∧
      h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
  have bits := add8 b0 (by omega)
  unfold refillStepM
  split
  next ne =>
    exact ⟨rfl, Int.le_of_lt (Int.lt_succ _),
      (show h.source + 1 ≤ h.sourceEnd by omega), bits, rfl, rfl, rfl⟩
  next => exact ⟨rfl, Int.le_refl _, src, bits, rfl, rfl, rfl⟩

theorem refillLoopM_facts (contents : List Int) {num : Int}
    (low : 0 ≤ num) (high : num ≤ 25) :
    ∀ (fuel : Nat) (h : Hdr), 0 ≤ h.bitcount → h.bitcount ≤ 32 → h.source ≤ h.sourceEnd →
      num ≤ h.bitcount + 8 * fuel →
      let h' := refillLoopM contents num fuel h
      h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧ h'.source ≤ h'.sourceEnd ∧
        num ≤ h'.bitcount ∧ h'.bitcount ≤ 32 ∧ h.bitcount ≤ h'.bitcount ∧
        h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd
  | 0, h, _, b1, src, enough =>
      ⟨rfl, Int.le_refl _, src, (show num ≤ h.bitcount by omega), b1, Int.le_refl _,
        rfl, rfl, rfl⟩
  | fuel + 1, h, b0, b1, src, enough => by
      rw [refillLoopM, slt_iff b0 b1 low high]
      by_cases lt : h.bitcount < num
      · rw [if_pos (by simpa using lt)]
        obtain ⟨e1, s1, s2, bc, d1, d2, d3⟩ := refillStepM_facts contents h b0 (by omega) src
        obtain ⟨f1, t1, t2, c1, c2, c3, g1, g2, g3⟩ :=
          refillLoopM_facts contents low high fuel (refillStepM contents h)
            (by omega) (by omega) (by omega) (by omega)
        exact ⟨f1.trans e1, Int.le_trans s1 t1, t2, c1, c2, by omega, g1.trans d1, g2.trans d2,
          g3.trans d3⟩
      · rw [if_neg (by simpa using lt)]
        exact ⟨rfl, Int.le_refl _, src, by omega, b1, Int.le_refl _, rfl, rfl, rfl⟩

theorem refillM_facts {contents : List Int} {h : Hdr} {num : Int} (sane : HdrSane h)
    (low : 0 ≤ num) (high : num ≤ 25) :
    let h' := refillM contents h num
    h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧ h'.source ≤ h'.sourceEnd ∧
      num ≤ h'.bitcount ∧ h'.bitcount ≤ 32 ∧ h.bitcount ≤ h'.bitcount ∧
      h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd :=
  refillLoopM_facts contents low high 5 h sane.1 sane.2.1 sane.2.2.1
    (by have := sane.1; omega)

end Facts_RefillM_
export Facts_RefillM_ (refillM_facts)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_GetbitsMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_of_range {w : Nat} {v : Int} (lo : 0 ≤ v) (hi : v < 2 ^ w) :
    BV.norm w v = v := by
  exact TinfP.norm_of_range lo hi

theorem mask_eq (n : Nat) (high : n ≤ 25) :
    BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 (n : Int)) 1 = 2 ^ n - 1 := by
  have all : ∀ m : Nat, m < 26 →
      BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 (m : Int)) 1 = (2 : Int) ^ m - 1 := by
    decide
  exact all n (by omega)

theorem and_le (a b : Int) (lo : 0 ≤ b) (hi : b < 2 ^ 64) :
    0 ≤ BV.binaryTotal 64 .and a b ∧ BV.binaryTotal 64 .and a b ≤ b := by
  have := TinfP.and_le_right 64 a b; rw [Int.emod_eq_of_lt lo hi] at this; exact ⟨TinfP.binaryTotal_nonneg _ _ _ _, this⟩

theorem sub_eq {x y : Int} (ylo : 0 ≤ y) (le : y ≤ x) (xhi : x < 2 ^ 32) :
    BV.binaryTotal 32 .sub x y = x - y := by
  bv_omega

theorem bits_lt (t num : Int) (low : 0 ≤ num) (high : num ≤ 25) :
    0 ≤ BV.norm 32 (BV.binaryTotal 64 .and (BV.norm 32 t)
      (BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 num) 1)) ∧
    BV.norm 32 (BV.binaryTotal 64 .and (BV.norm 32 t)
      (BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 num) 1)) < 2 ^ num.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le low
  have hn : n ≤ 25 := by omega
  rw [mask_eq n hn]
  have p : 2 ^ n ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) hn
  have p1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have cast : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by push_cast; rfl
  simp only [Int.toNat_natCast]
  rw [cast]
  obtain ⟨lo, hi⟩ := and_le (BV.norm 32 t) ((2 ^ n : Nat) - 1) (by omega) (by omega)
  rw [norm_of_range lo (by omega)]
  omega

theorem getbitsM_advance {contents : List Int} {h : Hdr} {num : Int} (sane : HdrSane h)
    (low : 0 ≤ num) (high : num ≤ 25) :
    HdrAdvance h (getbitsM contents h num).2 ∧ (getbitsM contents h num).2.dest = h.dest ∧
      0 ≤ (getbitsM contents h num).1 ∧ (getbitsM contents h num).1 < 2 ^ num.toNat := by
  obtain ⟨endEq, srcLe, srcEnd, numLe, bcHi, _, dsEq, dEq, deEq⟩ :=
    refillM_facts (contents := contents) sane low high
  obtain ⟨_, _, _, dsLe, dLe⟩ := sane
  obtain ⟨bitsLo, bitsHi⟩ := bits_lt (refillM contents h num).tag num low high
  have bc : BV.norm 32 (refillM contents h num).bitcount = (refillM contents h num).bitcount :=
    norm_of_range (by omega) (by omega)
  have bc' := sub_eq (x := (refillM contents h num).bitcount) low numLe (by omega)
  simp only [getbitsM, getbitsNoRefillM, HdrAdvance, HdrSane, bc, bc']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, bitsLo, bitsHi⟩ <;> omega

end Facts_GetbitsMAdvance_
export Facts_GetbitsMAdvance_ (getbitsM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_GetbitsBaseMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem binaryTotal_add32 (left right : Int) :
    BV.binaryTotal 32 .add left right = (left + right) % 2 ^ 32 := by
  bv_omega

theorem getbitsBaseM_advance {contents : List Int} {h : Hdr} {num base : Int} (sane : HdrSane h)
    (low : 0 ≤ num) (high : num ≤ 25) :
    HdrAdvance h (getbitsBaseM contents h num base).2 ∧
      (getbitsBaseM contents h num base).2.dest = h.dest ∧
      (0 ≤ base → base + 2 ^ num.toNat ≤ 4294967296 →
        base ≤ (getbitsBaseM contents h num base).1 ∧
          (getbitsBaseM contents h num base).1 < base + 2 ^ num.toNat) := by
  unfold getbitsBaseM
  split
  · refine ⟨⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩, rfl, ?_⟩
    intro nonneg fits
    rename_i zero
    have hnum : num = 0 := by
      have z := zero
      bv_omega
    subst hnum
    simp only [binaryTotal_add32]
    simp at fits ⊢
    rw [Int.emod_eq_of_lt nonneg (by omega)]
    omega
  · obtain ⟨adv, dest, lowR, highR⟩ := getbitsM_advance (contents := contents) sane low high
    refine ⟨adv, dest, ?_⟩
    intro nonneg fits
    show base ≤ BV.binaryTotal 32 .add base (getbitsM contents h num).1 ∧
      BV.binaryTotal 32 .add base (getbitsM contents h num).1 < base + 2 ^ num.toNat
    simp only [binaryTotal_add32]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

end Facts_GetbitsBaseMAdvance_
export Facts_GetbitsBaseMAdvance_ (getbitsBaseM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeSymMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem hdrAdvance_trans' {a b c : Hdr} (ab : HdrAdvance a b) (bc : HdrAdvance b c) :
    HdrAdvance a c := by
  obtain ⟨e1, s1, ds1, de1, d1, _⟩ := ab
  obtain ⟨e2, s2, ds2, de2, d2, sane2⟩ := bc
  exact ⟨e2.trans e1, Int.le_trans s1 s2, ds2.trans ds1, de2.trans de1, Int.le_trans d1 d2, sane2⟩

theorem decodeLoopM_advance {contents : List Int} {t : Huff} :
    ∀ (fuel : Nat) (base offs len : Int) (h : Hdr) (b o : Int) (h' : Hdr),
      HdrSane h → decodeLoopM contents t fuel base offs len h = some (b, o, h') →
      HdrAdvance h h' ∧ h'.dest = h.dest := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ e; simp [decodeLoopM] at e
  | succ n ih =>
    intro base offs len h b o h' sane e
    have g := getbitsM_advance (contents := contents) (h := h) (num := 1) sane (by decide) (by decide)
    simp only [decodeLoopM] at e
    split at e
    · split at e
      · cases e
        exact ⟨g.1, g.2.1⟩
      · obtain ⟨a, d⟩ := ih _ _ _ _ _ _ _ g.1.2.2.2.2.2 e
        exact ⟨hdrAdvance_trans' g.1 a, d.trans g.2.1⟩
    · cases e

theorem norm_lt' (width : Nat) (value : Int) : BV.norm width value < 2 ^ width := by
  have bound := (BitVec.ofInt width value).isLt
  simp only [BV.norm]
  rw [show (2 : Int) ^ width = ((2 ^ width : Nat) : Int) by push_cast; rfl]
  exact Int.ofNat_lt.mpr bound

theorem decodeSymM_advance {contents : List Int} {h h' : Hdr} {t : Huff} {sym : Int}
    (sane : HdrSane h) (decoded : decodeSymM contents h t = some (sym, h')) :
    HdrAdvance h h' ∧ h'.dest = h.dest ∧ 0 ≤ sym ∧ sym < 65536 := by
  unfold decodeSymM at decoded
  split at decoded
  · cases decoded
  · rename_i base offs h1 loop
    simp only at decoded
    split at decoded
    · cases decoded
      obtain ⟨a, d⟩ := decodeLoopM_advance _ _ _ _ _ _ _ _ sane loop
      exact ⟨a, d, Int.natCast_nonneg _, norm_lt' 16 _⟩
    · cases decoded

end Facts_DecodeSymMAdvance_
export Facts_DecodeSymMAdvance_ (decodeSymM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeSymMSome_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eq' (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem binaryTotal_add' (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_sub' (width : Nat) (left right : Int) :
    BV.binaryTotal width .sub left right = (left - right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_mul' (width : Nat) (left right : Int) :
    BV.binaryTotal width .mul left right = left * right % 2 ^ width := by
  bv_omega

theorem relation_slt32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .slt left right = decide (left < right) := by
  bv_omega

theorem relation_sle32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .sle left right = decide (left ≤ right) := by
  bv_omega

theorem count_nonneg (t : Huff) (l : Nat) : 0 ≤ t.count l := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_nonneg _ (by decide)

theorem count_lt (t : Huff) (l : Nat) : t.count l < 65536 := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_lt_of_pos _ (by decide)

theorem kraftLeft_le (t : Huff) (l : Nat) : kraftLeft t l ≤ 2 ^ l := by
  induction l with
  | zero => simp [kraftLeft]
  | succ l ih =>
      simp only [kraftLeft]
      have := count_nonneg t (l + 1)
      rw [Int.pow_succ]; omega

theorem sint32_small (n : Nat) (le : n ≤ 15) : sint32 (n : Int) = n := by
  unfold sint32
  have : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [norm_eq', this, Int.emod_eq_of_lt (by omega) (by omega)]; omega

end Facts_DecodeSymMSome_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_ReaderLocal_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

def Inside (lo hi : Int) (h : Hdr) : Prop :=
  lo ≤ h.source ∧ h.source ≤ hi ∧ h.sourceEnd = hi

theorem step_eq {c c' : List Int} {lo hi : Int}
    (same : ∀ address : Int, lo ≤ address → address < hi → cell c address = cell c' address)
    {h : Hdr} (hin : Inside lo hi h) :
    refillStepM c h = refillStepM c' h ∧ Inside lo hi (refillStepM c h) := by
  obtain ⟨h1, h2, h3⟩ := hin
  unfold refillStepM
  by_cases hne : h.source ≠ h.sourceEnd
  · have hlt : h.source < hi := by omega
    rw [same h.source h1 hlt]
    simp only [if_pos hne]
    exact ⟨trivial, by simp only [Inside]; omega⟩
  · simp only [if_neg hne]
    exact ⟨trivial, by simp only [Inside]; omega⟩

theorem loop_eq {c c' : List Int} {lo hi : Int}
    (same : ∀ address : Int, lo ≤ address → address < hi → cell c address = cell c' address)
    (num : Int) : ∀ (fuel : Nat) (h : Hdr), Inside lo hi h →
    refillLoopM c num fuel h = refillLoopM c' num fuel h ∧ Inside lo hi (refillLoopM c num fuel h)
  | 0, h, hin => ⟨rfl, hin⟩
  | fuel + 1, h, hin => by
    simp only [refillLoopM]
    split
    · obtain ⟨e, hin'⟩ := step_eq same hin
      rw [← e]
      exact loop_eq same num fuel _ hin'
    · exact ⟨rfl, hin⟩

end Facts_ReaderLocal_
end TinfP.Facts
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

abbrev F : ProcTable := LHL.Bench.Clib.Tinf.zlibUncompressProgram.table
abbrev specs : List (PName × Contract) := LHL.Bench.Clib.Tinf.Specs.contractTable
abbrev Γ : Contracts := specContracts F specs

theorem withMemory_arrs_mem (γ : Globals) (M : List Int) : (withMemory γ M).arrs "mem" = M := by
  simp [withMemory, Globals.putArr]
theorem withMemory_vars (γ : Globals) (M : List Int) : (withMemory γ M).vars = γ.vars := rfl
theorem withMemory_withMemory (γ : Globals) (M M' : List Int) :
    withMemory (withMemory γ M) M' = withMemory γ M' := by
  simp only [withMemory, Globals.putArr, Lib.upd_upd_same]
theorem withMemory_self (γ : Globals) : withMemory γ (memory γ) = γ := by
  cases γ; simp only [withMemory, Globals.putArr, memory, GlobalState.mk.injEq, true_and]
  funext a; simp [upd]; intro h; subst h; rfl
theorem memory_withMemory (γ : Globals) (M : List Int) : memory (withMemory γ M) = M :=
  withMemory_arrs_mem γ M
theorem withMemory_setVar (γ : Globals) (M : List Int) (x : GVar) (v : Int) :
    (withMemory γ M).setVar x v = withMemory (γ.setVar x v) M := rfl

/-- The state after a store into `mem`. -/
theorem updArr_mem (γ : Globals) (M : List Int) (l : Var → Int) (arr : List Int) :
    State.updArr ⟨withMemory γ M, l⟩ "mem" arr = ⟨withMemory γ arr, l⟩ := by
  simp only [State.updArr]; congr 1
  exact withMemory_withMemory γ M arr

/-- A read of `mem`: the cell under the bounds, a fault outside. -/
def readMem (M : List Int) (i : Int) : Except Fault Int :=
  if 0 ≤ i ∧ i.toNat < M.length then .ok (cell M i) else .error .readOutOfBounds

theorem readMem_ok {M : List Int} {i : Int} (h0 : 0 ≤ i) (h1 : i < M.length) :
    readMem M i = .ok (cell M i) := by
  unfold readMem; rw [if_pos ⟨h0, by omega⟩]

theorem ev_aread_mem {γ : Globals} {M : List Int} {l : Var → Int} {idx : Expr} :
    evalExpr (.aread "mem" idx) ⟨withMemory γ M, l⟩ =
      (evalExpr idx ⟨withMemory γ M, l⟩).bind fun i => readMem M i := by
  rw [Lib.evalExpr_aread]
  simp only [withMemory_arrs_mem, cell, List.getD_eq_getElem?_getD, readMem]

theorem ev_bvCast {σ : State} {w : Nat} {e : Expr} :
    evalExpr (.bvCast w e) σ = (evalExpr e σ).bind fun v => .ok (BV.norm w v) := by
  simp only [evalExpr]; cases evalExpr e σ <;> rfl
theorem ev_bvUnop {σ : State} {w : Nat} {op : BvUnOp} {e : Expr} :
    evalExpr (.bvUnop w op e) σ = (evalExpr e σ).bind fun v => .ok (BV.unary w op v) := by
  simp only [evalExpr]; cases evalExpr e σ <;> rfl
theorem ev_bvCmp {σ : State} {w : Nat} {op : BvCmpOp} {e₁ e₂ : Expr} :
    evalBExpr (.bvCmp w op e₁ e₂) σ =
      (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => .ok (BV.relation w op v₁ v₂) :=
  Lib.evalBExpr_bvCmp

theorem ap_add {w : Nat} {a b : Int} : BvBinOp.apply w .add a b = .ok (BV.binaryTotal w .add a b) := rfl
theorem ap_sub {w : Nat} {a b : Int} : BvBinOp.apply w .sub a b = .ok (BV.binaryTotal w .sub a b) := rfl
theorem ap_mul {w : Nat} {a b : Int} : BvBinOp.apply w .mul a b = .ok (BV.binaryTotal w .mul a b) := rfl
theorem ap_and {w : Nat} {a b : Int} : BvBinOp.apply w .and a b = .ok (BV.binaryTotal w .and a b) := rfl
theorem ap_or {w : Nat} {a b : Int} : BvBinOp.apply w .or a b = .ok (BV.binaryTotal w .or a b) := rfl
theorem ap_xor {w : Nat} {a b : Int} : BvBinOp.apply w .xor a b = .ok (BV.binaryTotal w .xor a b) := rfl
theorem ap_shl {w : Nat} {a b : Int} : BvBinOp.apply w .shl a b = .ok (BV.binaryTotal w .shl a b) := rfl
theorem ap_lshr {w : Nat} {a b : Int} : BvBinOp.apply w .lshr a b = .ok (BV.binaryTotal w .lshr a b) := rfl
theorem ap_urem {w : Nat} {a b : Int} (h : b % 2 ^ w ≠ 0) :
    BvBinOp.apply w .urem a b = .ok (BV.binaryTotal w .urem a b) := by
  simp only [BV.binaryTotal, Lib.bvBinop_urem, h, if_false]
theorem ap_udiv {w : Nat} {a b : Int} (h : b % 2 ^ w ≠ 0) :
    BvBinOp.apply w .udiv a b = .ok (BV.binaryTotal w .udiv a b) := by
  simp only [BV.binaryTotal, Lib.bvBinop_udiv, h, if_false]

theorem ite_ok {ε α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (.ok a : Except ε α) else .ok b) = .ok (if c then a else b) := by
  split <;> rfl

section Steps
variable {F : ProcTable} {Γ : Contracts}

theorem lassign_seq' {g : Globals} {l : Var → Int} {x : Var} {e : Expr} {c : Cmd} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : WpD F Γ c Q ⟨g, upd l x v⟩) :
    WpD F Γ (.seq (.lassign x e) c) Q ⟨g, l⟩ := WpD.lassign_seq he k
theorem lassign' {g : Globals} {l : Var → Int} {x : Var} {e : Expr} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : Q (.ok ⟨g, upd l x v⟩)) :
    WpD F Γ (.lassign x e) Q ⟨g, l⟩ := WpD.lassign he k
theorem gassign_seq' {g : Globals} {l : Var → Int} {x : GVar} {e : Expr} {c : Cmd} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : WpD F Γ c Q ⟨g.setVar x v, l⟩) :
    WpD F Γ (.seq (.gassign x e) c) Q ⟨g, l⟩ := WpD.gassign_seq he k
theorem gassign' {g : Globals} {l : Var → Int} {x : GVar} {e : Expr} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : Q (.ok ⟨g.setVar x v, l⟩)) :
    WpD F Γ (.gassign x e) Q ⟨g, l⟩ := WpD.gassign he k
theorem retv_seq' {σ : State} {e : Expr} {c : Cmd} {Q : Exit → Prop} {v : Int}
    (he : evalExpr e σ = .ok v) (k : Q (.ret (some v) σ)) : WpD F Γ (.seq (.retv e) c) Q σ :=
  WpD.seq_wp (.retv he k)
theorem retv' {σ : State} {e : Expr} {Q : Exit → Prop} {v : Int}
    (he : evalExpr e σ = .ok v) (k : Q (.ret (some v) σ)) : WpD F Γ (.retv e) Q σ := .retv he k
end Steps

theorem fold_sint32 (v : Int) : BV.norm 32 (v + 2147483648) - 2147483648 = sint32 v := rfl

theorem sint32_small {x : Int} (lo : 0 ≤ x) (hi : x < 2147483648) : sint32 x = x := by
  unfold sint32; bv_omega

theorem hdrAdvance_trans {a b c : Hdr} (left : HdrAdvance a b) (right : HdrAdvance b c) :
    HdrAdvance a c := by
  obtain ⟨e1, s1, ds1, de1, d1, -⟩ := left
  obtain ⟨e2, s2, ds2, de2, d2, sane⟩ := right
  exact ⟨e2.trans e1, Int.le_trans s1 s2, ds2.trans ds1, de2.trans de1, Int.le_trans d1 d2, sane⟩

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem call_void_seq' {g : Globals} {l : Var → Int} {p : PName} {args : List Expr} {c : Cmd}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.void pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ g', post (g, vs) g' → WpD F Γ c Q ⟨g', l⟩) :
    WpD F Γ (.seq (.call p args) c) Q ⟨g, l⟩ := by
  refine WpD.seq_wp (WpD.call_void hs ha hp hlen hpre fun g' hg' => ?_)
  exact k g' hg'

theorem call_void' {g : Globals} {l : Var → Int} {p : PName} {args : List Expr}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.void pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ g', post (g, vs) g' → Q (.ok ⟨g', l⟩)) :
    WpD F Γ (.call p args) Q ⟨g, l⟩ :=
  WpD.call_void hs ha hp hlen hpre k

theorem lcall_seq' {g : Globals} {l : Var → Int} {x : Var} {p : PName} {args : List Expr} {c : Cmd}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → Int → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ v g', post (g, vs) v g' → WpD F Γ c Q ⟨g', upd l x v⟩) :
    WpD F Γ (.seq (.lcall x p args) c) Q ⟨g, l⟩ := by
  refine WpD.seq_wp (WpD.lcall_returning hs ha hp hlen hpre fun v g' hg' => ?_)
  exact k v g' hg'

theorem lcall' {g : Globals} {l : Var → Int} {x : Var} {p : PName} {args : List Expr}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → Int → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ v g', post (g, vs) v g' → Q (.ok ⟨g', upd l x v⟩)) :
    WpD F Γ (.lcall x p args) Q ⟨g, l⟩ :=
  WpD.lcall_returning hs ha hp hlen hpre k

section Stores
variable {F : ProcTable} {Γ : Contracts}

theorem store_mem_seq {γ : Globals} {M : List Int} {l : Var → Int} {idx val : Expr} {c : Cmd}
    {Q : Exit → Prop} {i v : Int}
    (hi : evalExpr idx ⟨withMemory γ M, l⟩ = .ok i) (hv : evalExpr val ⟨withMemory γ M, l⟩ = .ok v)
    (h0 : 0 ≤ i) (hlt : i < M.length) (k : WpD F Γ c Q ⟨withMemory γ (setCell M i v), l⟩) :
    WpD F Γ (.seq (.store "mem" idx val) c) Q ⟨withMemory γ M, l⟩ := by
  refine WpD.store_seq hi hv h0 (by simp only [withMemory_arrs_mem]; omega) ?_
  simp only [withMemory_arrs_mem, updArr_mem]; exact k

theorem store_mem {γ : Globals} {M : List Int} {l : Var → Int} {idx val : Expr}
    {Q : Exit → Prop} {i v : Int}
    (hi : evalExpr idx ⟨withMemory γ M, l⟩ = .ok i) (hv : evalExpr val ⟨withMemory γ M, l⟩ = .ok v)
    (h0 : 0 ≤ i) (hlt : i < M.length) (k : Q (.ok ⟨withMemory γ (setCell M i v), l⟩)) :
    WpD F Γ (.store "mem" idx val) Q ⟨withMemory γ M, l⟩ := by
  refine WpD.store hi hv h0 (by simp only [withMemory_arrs_mem]; omega) ?_
  simp only [withMemory_arrs_mem, updArr_mem]; exact k

end Stores

section Hdr
variable {M : List Int} {d : Int} {h : Hdr}

theorem putHdr_length (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : (putHdr M d h).length = M.length :=
  Support.writeBlock_length d0 (by simp [Hdr.cells]; omega)

theorem cell_putHdr_k (k : Nat) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) (hk : k < 8) :
    cell (putHdr M d h) (d + k) = h.cells.getD k 0 :=
  Support.cell_writeBlock_inside d0 (by simp [Hdr.cells]; omega) (by simp [Hdr.cells]; omega)

theorem cell_putHdr0 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : cell (putHdr M d h) d = h.source := by
  have := cell_putHdr_k (h := h) 0 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr1 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 1) = h.sourceEnd := by
  have := cell_putHdr_k (h := h) 1 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr2 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : cell (putHdr M d h) (d + 2) = h.tag := by
  have := cell_putHdr_k (h := h) 2 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr3 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 3) = h.bitcount := by
  have := cell_putHdr_k (h := h) 3 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr4 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 4) = h.overflow := by
  have := cell_putHdr_k (h := h) 4 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr5 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 5) = h.destStart := by
  have := cell_putHdr_k (h := h) 5 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr6 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : cell (putHdr M d h) (d + 6) = h.dest := by
  have := cell_putHdr_k (h := h) 6 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr7 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 7) = h.destEnd := by
  have := cell_putHdr_k (h := h) 7 d0 fits (by decide); simpa [Hdr.cells] using this

theorem cell_putHdr_out {a : Int} (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) (a0 : 0 ≤ a)
    (out : a < d ∨ d + 8 ≤ a) : cell (putHdr M d h) a = cell M a :=
  Support.cell_writeBlock_outside d0 (by simp [Hdr.cells]; omega) a0 (by simp [Hdr.cells]; omega)

theorem setCell_putHdr_k (k : Nat) (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) (hk : k < 8) :
    setCell (putHdr M d h) (d + k) v = writeBlock M d (h.cells.set k v) :=
  (Support.writeBlock_set (contents := M) (cells := h.cells) (index := k) (value := v) d0
    (by simp [Hdr.cells]; omega) (by simp [Hdr.cells]; omega)).symm

theorem setCell_putHdr0 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) d v = putHdr M d { h with source := v } := by
  have := setCell_putHdr_k (h := h) 0 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int, Int.add_zero] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr2 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 2) v = putHdr M d { h with tag := v } := by
  have := setCell_putHdr_k (h := h) 2 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr3 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 3) v = putHdr M d { h with bitcount := v } := by
  have := setCell_putHdr_k (h := h) 3 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr4 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 4) v = putHdr M d { h with overflow := v } := by
  have := setCell_putHdr_k (h := h) 4 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr6 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 6) v = putHdr M d { h with dest := v } := by
  have := setCell_putHdr_k (h := h) 6 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl

end Hdr

theorem writeBlock_length' {M xs : List Int} {b : Int} (fits : b.toNat + xs.length ≤ M.length) :
    (writeBlock M b xs).length = M.length := by
  unfold writeBlock; simp only [List.length_append, List.length_take, List.length_drop]; omega

theorem setCell_length (M : List Int) (a v : Int) : (setCell M a v).length = M.length :=
  List.length_set ..

/-- Side conditions of the evaluation lemmas: linear arithmetic, list lengths computed first. -/
macro "tlen0" : tactic => `(tactic| ((try simp only [setCell_length, List.length_map, List.length_range,
  List.length_set, List.length_append, List.length_cons, List.length_nil, List.length_singleton,
  Int.natCast_add]) <;> omega))

macro "tlen" : tactic => `(tactic| ((try simp (disch := tlen0) only [writeBlock_length', setCell_length,
  List.length_map, List.length_range, List.length_set, List.length_append, List.length_cons,
  List.length_nil, List.length_singleton, Int.natCast_add]) <;> omega))

macro "tdisch" : tactic => `(tactic| first
  | omega
  | ((try simp (disch := tlen) only [writeBlock_length', putHdr_length, setCell_length]) <;> tlen)
  | fail "tdisch")

/-- Evaluation of an expression or guard on a state `⟨withMemory γ M, l⟩`: the
operators as the models write them (`BV.norm`, `BV.binaryTotal`, `BV.relation`),
memory reads as `cell` under bounds that `omega` finds in the context. -/
syntax "tev" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tev $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| ((simp (disch := tdisch) only [↓ Lib.evalBExpr_not_eq, ↓ Lib.evalBExpr_and_eq_true,
      ↓ Lib.evalBExpr_and_eq_false, ↓ Lib.evalBExpr_or_eq_true, ↓ Lib.evalBExpr_or_eq_false, Lib.evalExpr_lit, Lib.evalExpr_lvar, Lib.evalExpr_gvar,
      ev_aread_mem, Lib.evalExpr_intBinop, Lib.intBinop_add, Lib.intBinop_sub, Lib.intBinop_mul,
      Lib.evalExpr_bvLit, ev_bvCast, ev_bvUnop, Lib.evalExpr_bvBinop, ap_add, ap_sub, ap_mul, ap_and,
      ap_or, ap_xor, ap_shl, ap_lshr, ap_urem, ap_udiv, ev_bvCmp, Lib.evalBExpr_intCmp, Lib.intCmp_eq,
      Lib.intCmp_ne, Lib.intCmp_lt, Lib.intCmp_le, Lib.intCmp_gt, Lib.intCmp_ge, Lib.evalBExpr_not,
      Lib.evalBExpr_and, Lib.evalBExpr_or, Lib.evalBExpr_tt, Lib.evalBExpr_ff, Lib.evalArgs_nil,
      Lib.evalArgs_cons, Lib.evalExpr_intUnop, Lib.intUnop_neg, Lib.bind_ok, Lib.ite_bind, ite_ok, readMem_ok, Lib.upd_apply, Var.mk.injEq, String.reduceEq, reduceIte,
      ite_true, ite_false, Except.ok.injEq, Int.reducePow, Int.reduceMod, Int.reduceAdd, Int.add_zero,
      Int.reduceNeg, Bool.not_true, Bool.not_false, Expr.ofNat_def, Expr.neg_def, Expr.add_def,
      Expr.sub_def, Expr.mul_def, Expr.div_def, Expr.mod_def, fold_sint32, sint32_small, putHdr_length, cell_putHdr0,
      cell_putHdr1, cell_putHdr2, cell_putHdr3, cell_putHdr4, cell_putHdr5, cell_putHdr6, cell_putHdr7,
      cell_putHdr_out, $xs,*]) <;> try rfl))

/-- A goal on fixed-width values (no hypothesis rewritten): the operations as `Int`
formulas, case splits on the signed readings, `omega`. -/
macro "bv_goal" : tactic => `(tactic| ((try simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult,
      bv_ule, bv_slt, bv_sle, Int.bmod_def, Bool.not_eq_false', Bool.not_eq_true', Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.not_false, Bool.or_eq_false_iff, Int.reducePow, Nat.reducePow, Int.cast_ofNat_Int,
      Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub, Int.reduceNeg,
      Int.zero_emod, decide_eq_decide, Bool.eq_not, ne_eq, sint32]) <;>
    (repeat' split) <;>
    (try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false]) <;> omega))

/-- A guard's value: `tev`, then `bv_goal`. -/
syntax "tguard" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tguard $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| (tev [$xs,*] <;> bv_goal))

/-- A store into `mem` (`store_mem_seq` or `store_mem`): index and value by `tev`, bounds by
`omega` after the lengths are rewritten. -/
syntax "tstore" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tstore $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| first
      | (apply store_mem_seq; tev [$xs,*]; tev [$xs,*]; omega;
          ((try simp (disch := tdisch) only [putHdr_length, $xs,*]); tdisch))
      | (apply store_mem; tev [$xs,*]; tev [$xs,*]; omega;
          ((try simp (disch := tdisch) only [putHdr_length, $xs,*]); tdisch))
      | fail "tstore")

/-- Header stores back into `putHdr` form. -/
macro "thdr" : tactic => `(tactic| simp (disch := tdisch) only [setCell_putHdr0, setCell_putHdr2,
  setCell_putHdr3, setCell_putHdr4, setCell_putHdr6, onOk_ok])

/-- One step of symbolic execution. -/
syntax "tstep" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tstep $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| first
      | refine WpD.seq_assoc ?_
      | refine WpD.skip_seq ?_
      | (apply lassign_seq'; tev [$xs,*])
      | (apply gassign_seq'; tev [$xs,*])
      | (tstore [$xs,*]; try thdr)
      | (apply retv_seq'; tev [$xs,*])
      | (apply lassign'; tev [$xs,*])
      | (apply gassign'; tev [$xs,*])
      | (apply retv'; tev [$xs,*])
      | refine WpD.skip ?_
      | (apply WpD.ite_true_seq; tguard [$xs,*])
      | (apply WpD.ite_false_seq; tguard [$xs,*])
      | (apply WpD.ite_true; tguard [$xs,*])
      | (apply WpD.ite_false; tguard [$xs,*])
      | fail "tstep")

/-- A call by contract (`lcall_seq'`, `call_void_seq'`, `lcall'`, `call_void'`): the contract,
the arguments by `tev`, the callee and the arity; the precondition and the continuation are
left, in that order. -/
syntax "tcall" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tcall $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| first
      | (apply lcall_seq'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | (apply call_void_seq'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | (apply lcall'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | (apply call_void'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | fail "tcall")

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Meaning
namespace Meaning_AdlerMEq_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem add_nat (a b : Nat) (h : a + b < 2 ^ 32) :
    BV.binaryTotal 32 .add (a : Int) (b : Int) = ((a + b : Nat) : Int) := by
  simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
    bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
    Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
  repeat' split
  all_goals omega

theorem urem_nat (a : Nat) (h : a < 2 ^ 32) :
    BV.binaryTotal 32 .urem (a : Int) 65521 = ((a % 65521 : Nat) : Int) := by
  simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
    bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
    Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
  repeat' split
  all_goals omega

theorem norm8 (b : Int) (h0 : 0 ≤ b) (h1 : b < 256) : BV.norm 8 b = ((b.toNat : Nat) : Int) := by
  simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
    bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
    Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
  repeat' split
  all_goals omega

theorem shl_nat (s2 : Nat) (h2 : s2 < 65536) :
    BV.binaryTotal 32 .shl (s2 : Int) 16 = ((s2 * 65536 : Nat) : Int) := by
  simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
    bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
    Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
  repeat' split
  all_goals omega

theorem or_nat (s1 s2 : Nat) (h1 : s1 < 65536) (h2 : s2 < 65536) :
    BV.binaryTotal 32 .or ((s2 * 65536 : Nat) : Int) (s1 : Int) =
      ((s2 * 65536 + s1 : Nat) : Int) := by
  have e1 : ((s2 * 65536 : Nat) : Int) = (s2 : Int) * 2 ^ 16 := by simp only [Int.reducePow]; omega
  rw [e1, TinfP.bv_or_disjoint (Int.natCast_nonneg _) (by simp only [Int.reducePow]; omega)
    (Int.natCast_nonneg _) (by simp only [Int.reducePow]; omega)]
  simp only [Int.reducePow]; omega

def rawSums (init : Nat × Nat) (bytes : List Nat) : Nat × Nat :=
  bytes.foldl (fun s b => (s.1 + b, s.2 + (s.1 + b))) init

theorem adlerSums_mod (bytes : List Nat) : ∀ x y : Nat,
    ZlibFormat.adlerSums (x % 65521, y % 65521) bytes =
      ((rawSums (x, y) bytes).1 % 65521, (rawSums (x, y) bytes).2 % 65521) := by
  induction bytes with
  | nil => intro x y; rfl
  | cons b rest ih =>
    intro x y
    rw [ZlibFormat.adlerSums_cons]
    have : ZlibFormat.adlerStep (x % 65521, y % 65521) b =
        ((x + b) % 65521, (y + (x + b)) % 65521) := by
      simp only [ZlibFormat.adlerStep, Prod.mk.injEq]
      omega
    rw [this, ih]
    rfl

theorem adlerSums_lt (bytes : List Nat) : ∀ s : Nat × Nat, s.1 < 65521 → s.2 < 65521 →
    (ZlibFormat.adlerSums s bytes).1 < 65521 ∧ (ZlibFormat.adlerSums s bytes).2 < 65521 := by
  induction bytes with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons b rest ih =>
    intro s _ _
    rw [ZlibFormat.adlerSums_cons]
    exact ih (ZlibFormat.adlerStep s b) (by simp only [ZlibFormat.adlerStep]; omega)
      (by simp only [ZlibFormat.adlerStep]; omega)

theorem fold_eq (chunk : List Int) (bytes : ByteString chunk) : ∀ x y k : Nat,
    x ≤ 65520 + 255 * k → 2 * y ≤ 131040 * (k + 1) + 255 * (k * (k + 1)) →
    k + chunk.length ≤ 5552 →
    chunk.foldl adlerByteM ((x : Int), (y : Int)) =
        (((rawSums (x, y) (chunk.map Int.toNat)).1 : Int),
          ((rawSums (x, y) (chunk.map Int.toNat)).2 : Int)) ∧
      (rawSums (x, y) (chunk.map Int.toNat)).1 < 2 ^ 32 ∧
      (rawSums (x, y) (chunk.map Int.toNat)).2 < 2 ^ 32 := by
  induction chunk with
  | nil =>
    intro x y k hx hy hk
    have hkk : k * (k + 1) ≤ 5552 * 5553 := Nat.mul_le_mul (by simp at hk; omega) (by simp at hk; omega)
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [rawSums, List.map_nil, List.foldl_nil] <;> omega
  | cons b rest ih =>
    intro x y k hx hy hk
    have hb := bytes b List.mem_cons_self
    have hrest : ByteString rest := fun v hv => bytes v (List.mem_cons_of_mem _ hv)
    simp only [List.length_cons] at hk
    have hkk : k * (k + 1) ≤ 5551 * 5552 := Nat.mul_le_mul (by omega) (by omega)
    have hsq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * k + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hbt : b = ((b.toNat : Nat) : Int) := by omega
    have step : adlerByteM ((x : Int), (y : Int)) b =
        (((x + b.toNat : Nat) : Int), ((y + (x + b.toNat) : Nat) : Int)) := by
      simp only [adlerByteM]
      rw [norm8 b hb.1 hb.2, add_nat _ _ (by omega), add_nat _ _ (by omega)]
    rw [List.foldl_cons, step, List.map_cons]
    exact ih hrest _ _ (k + 1) (by omega) (by rw [hsq]; omega) (by omega)

theorem chunk_eq (chunk : List Int) (bytes : ByteString chunk)
    (short : chunk.length ≤ 5552) (x y : Nat) (hx : x < 65521) (hy : y < 65521) :
    adlerChunkM ((x : Int), (y : Int)) chunk =
      (((ZlibFormat.adlerSums (x, y) (chunk.map Int.toNat)).1 : Int),
        ((ZlibFormat.adlerSums (x, y) (chunk.map Int.toNat)).2 : Int)) := by
  obtain ⟨he, h1, h2⟩ := fold_eq chunk bytes x y 0 (by omega) (by omega) (by omega)
  simp only [adlerChunkM, Adler32.A32_BASE]
  rw [he, urem_nat _ h1, urem_nat _ h2]
  have := adlerSums_mod (chunk.map Int.toNat) x y
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  rw [this]

theorem loop_eq : ∀ (n : Nat) (bytes : List Int), bytes.length ≤ n → ByteString bytes →
    ∀ x y : Nat, x < 65521 → y < 65521 →
    adlerLoopM ((x : Int), (y : Int)) bytes =
      (((ZlibFormat.adlerSums (x, y) (bytes.map Int.toNat)).1 : Int),
        ((ZlibFormat.adlerSums (x, y) (bytes.map Int.toNat)).2 : Int)) := by
  intro n
  induction n with
  | zero =>
    intro bytes hlen _ x y _ _
    have : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [adlerLoopM]
    rfl
  | succ n ih =>
    intro bytes hlen hbytes x y hx hy
    by_cases hnil : bytes = []
    · subst hnil
      rw [adlerLoopM]
      rfl
    · rw [adlerLoopM, if_neg hnil]
      have htake : ByteString (bytes.take 5552) := fun v hv => hbytes v (List.mem_of_mem_take hv)
      have hdrop : ByteString (bytes.drop 5552) := fun v hv => hbytes v (List.mem_of_mem_drop hv)
      have hne : bytes.length ≠ 0 := fun h => hnil (List.eq_nil_of_length_eq_zero h)
      have hlt := adlerSums_lt ((bytes.take 5552).map Int.toNat) (x, y) hx hy
      rw [chunk_eq _ htake (by simp; omega) x y hx hy]
      rw [ih _ (by simp; omega) hdrop _ _ hlt.1 hlt.2]
      rw [← ZlibFormat.adlerSums_append, ← List.map_append, List.take_append_drop]

theorem adlerM_eq {bytes : List Int} (byteString : ByteString bytes) :
    adlerM bytes = (ZlibFormat.adler32 (bytes.map Int.toNat) : Int) := by
  have hloop := loop_eq bytes.length bytes (Nat.le_refl _) byteString 1 0 (by omega) (by omega)
  have hlt := adlerSums_lt (bytes.map Int.toNat) (1, 0) (by decide) (by decide)
  simp only [adlerM, ZlibFormat.adler32]
  rw [show ((1 : Int), (0 : Int)) = (((1 : Nat) : Int), ((0 : Nat) : Int)) from rfl, hloop]
  dsimp only
  rw [shl_nat _ (by omega), or_nat _ _ (by omega) (by omega)]

end Meaning_AdlerMEq_
export Meaning_AdlerMEq_ (adlerM_eq)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ReadBe32MEq_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- `BV.norm 8` is the identity on a byte. -/
theorem norm8_nat {n : Nat} (h : n < 256) : BV.norm 8 (n : Int) = n := by
  bv_omega

/-- The or of four shifted bytes is their sum. -/
theorem or_bytes {a b c d : Nat} (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    a <<< 24 ||| b <<< 16 ||| c <<< 8 ||| d = a * 16777216 + b * 65536 + c * 256 + d := by
  have e : a <<< 24 ||| b <<< 16 ||| c <<< 8 ||| d =
      (((a <<< 8 ||| b) <<< 8 ||| c) <<< 8 ||| d) := by
    rw [Nat.shiftLeft_or_distrib, Nat.shiftLeft_or_distrib, Nat.shiftLeft_or_distrib,
      ← Nat.shiftLeft_add, ← Nat.shiftLeft_add, ← Nat.shiftLeft_add]
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b < 2 ^ 8),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : c < 2 ^ 8),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : d < 2 ^ 8)]
  simp only [Nat.shiftLeft_eq]
  omega

/-- The 32-bit or of four shifted bytes is their big-endian value. -/
theorem be32_nat {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (hd : d < 256) :
    BV.binaryTotal 32 .or
      (BV.binaryTotal 32 .or
        (BV.binaryTotal 32 .or
          (BV.binaryTotal 32 .shl (a : Int) 24)
          (BV.binaryTotal 32 .shl (b : Int) 16))
        (BV.binaryTotal 32 .shl (c : Int) 8))
      (d : Int) = (a : Int) * 16777216 + b * 65536 + c * 256 + d := by
  have s : ∀ (x : Nat) (n : Int), 0 ≤ n → n ≤ 24 → x < 256 →
      BV.binaryTotal 32 .shl (x : Int) n = ((x <<< n.toNat : Nat) : Int) := by
    intro x n n0 n1 hx
    have hp : 2 ^ n.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : x * 2 ^ n.toNat < 2 ^ 32 := by
      calc x * 2 ^ n.toNat < 256 * 2 ^ 24 :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)) (Nat.mul_le_mul_left _ hp)
        _ = 2 ^ 32 := rfl
    rw [TinfP.bv_shl, Int.emod_eq_of_lt n0 (by simp only [Int.reducePow]; omega), Nat.shiftLeft_eq]
    rw [Int.emod_eq_of_lt (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (LHL.Lib.two_pow_pos _)))
      (by exact_mod_cast hlt)]
    push_cast; rfl
  have o : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 →
      BV.binaryTotal 32 .or (x : Int) (y : Int) = ((x ||| y : Nat) : Int) := by
    intro x y hx hy
    rw [TinfP.bv_or, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy), Int.toNat_natCast, Int.toNat_natCast]
  have b24 : a <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have b16 : b <<< 16 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have b8 : c <<< 8 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  rw [s a 24 (by decide) (by decide) ha, s b 16 (by decide) (by decide) hb, s c 8 (by decide) (by decide) hc]
  simp only [Int.reduceToNat]
  rw [o _ _ b24 b16, o _ _ (Nat.or_lt_two_pow b24 b16) b8,
    o _ _ (Nat.or_lt_two_pow (Nat.or_lt_two_pow b24 b16) b8) (by omega), or_bytes hb hc hd]
  omega

theorem readBe32M_eq {contents : List Int} {p : Int}
    (bytes : ∀ i : Int, 0 ≤ i → i < 4 → 0 ≤ cell contents (p + i) ∧ cell contents (p + i) < 256) :
    readBe32M contents p =
      cell contents p * 16777216 + cell contents (p + 1) * 65536 + cell contents (p + 2) * 256 +
        cell contents (p + 3) := by
  have b0 := bytes 0 (by omega) (by omega)
  have b1 := bytes 1 (by omega) (by omega)
  have b2 := bytes 2 (by omega) (by omega)
  have b3 := bytes 3 (by omega) (by omega)
  rw [Int.add_zero] at b0
  obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le b0.1
  obtain ⟨b, eb⟩ := Int.eq_ofNat_of_zero_le b1.1
  obtain ⟨c, ec⟩ := Int.eq_ofNat_of_zero_le b2.1
  obtain ⟨d, ed⟩ := Int.eq_ofNat_of_zero_le b3.1
  rw [ea] at b0; rw [eb] at b1; rw [ec] at b2; rw [ed] at b3
  unfold readBe32M
  rw [ea, eb, ec, ed, norm8_nat (by omega), norm8_nat (by omega), norm8_nat (by omega),
    norm8_nat (by omega)]
  exact be32_nat (by omega) (by omega) (by omega) (by omega)

end Meaning_ReadBe32MEq_
export Meaning_ReadBe32MEq_ (readBe32M_eq)
end TinfP.Meaning
namespace TinfP.Facts
namespace Facts_BlockStepMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib
open LHL.Task.TinfP.Support

theorem norm32_eq (value : Int) : BV.norm 32 value = value % 4294967296 := by
  bv_omega

theorem sint32_eq (value : Int) :
    sint32 value = (value + 2147483648) % 4294967296 - 2147483648 := by
  simp only [sint32, norm32_eq]

/-- The cells a fold of `setCell` writes at `dest + i`, `i` in `indices`, are the only ones it
changes; it keeps the length. -/
theorem foldl_setCell_frame (f : List Int → Nat → Int) (dest : Int) (nonneg : 0 ≤ dest) :
    ∀ (indices : List Nat) (acc : List Int),
      (indices.foldl (fun acc (i : Nat) => setCell acc (dest + i) (f acc i)) acc).length =
          acc.length ∧
        ∀ address : Int, 0 ≤ address → (∀ i ∈ indices, address ≠ dest + i) →
          cell (indices.foldl (fun acc (i : Nat) => setCell acc (dest + i) (f acc i)) acc)
              address = cell acc address
  | [], acc => by simp
  | i :: rest, acc => by
      obtain ⟨len, frame⟩ := foldl_setCell_frame f dest nonneg rest
        (setCell acc (dest + i) (f acc i))
      refine ⟨by rw [List.foldl_cons, len]; simp [setCell], ?_⟩
      intro address addressNonneg apart
      simp only [List.foldl_cons]
      rw [frame address addressNonneg (fun j mem => apart j (List.mem_cons_of_mem _ mem))]
      have ne : address ≠ dest + i := apart i List.mem_cons_self
      simp only [cell, setCell]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
      have : (dest + (i : Int)).toNat ≠ address.toNat := by omega
      simp [this]

theorem copyMatchM_frame {contents : List Int} {dest offs length : Int}
    (nonneg : 0 ≤ dest) :
    (copyMatchM contents dest offs length).length = contents.length ∧
      ∀ address : Int, 0 ≤ address → ¬ (dest ≤ address ∧ address < dest + sint32 length) →
        cell (copyMatchM contents dest offs length) address = cell contents address := by
  obtain ⟨len, frame⟩ := foldl_setCell_frame
    (fun acc (i : Nat) =>
      BV.norm 8 (cell acc (dest + sint32 (BV.binaryTotal 32 .sub (i : Int) offs))))
    dest nonneg (List.range (sint32 length).toNat) contents
  refine ⟨len, fun address addressNonneg outside => frame address addressNonneg ?_⟩
  intro i mem
  have := List.mem_range.mp mem
  omega

/-- A step ending with `putHdr mid d newh` from a memory `mid` that changed only cells between
the old and the new `dest`. -/
theorem putHdr_frame {d : Int} {contents mid : List Int} {newh : Hdr}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length)
    (advance : HdrAdvance (hdrOf contents d) newh) (len : mid.length = contents.length)
    (frame : ∀ address : Int, 0 ≤ address →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < newh.dest) →
      cell mid address = cell contents address) :
    Advance d contents (putHdr mid d newh) ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr mid d newh) d).dest) →
        cell (putHdr mid d newh) address = cell mid address ∧
          cell mid address = cell contents address) := by
  have size : Data.size = 618 := by decide
  have cellsLen : newh.cells.length = 8 := rfl
  have hdrFits : d + hdrCells ≤ mid.length := by simp only [hdrCells]; omega
  have blockFits : d.toNat + newh.cells.length ≤ mid.length := by
    simp only [hdrCells] at hdrFits; omega
  have back : hdrOf (putHdr mid d newh) d = newh := hdrOf_putHdr nonneg hdrFits
  have outside : ∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
      cell (putHdr mid d newh) address = cell mid address := by
    intro address addressNonneg notHdr
    apply cell_writeBlock_outside nonneg blockFits addressNonneg
    simp only [hdrCells] at notHdr; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [putHdr, writeBlock_length nonneg blockFits, len]
  · rw [back]; exact advance
  · intro address addressNonneg below apart
    rw [back] at apart
    rw [outside address addressNonneg (by omega)]
    exact frame address addressNonneg apart
  · intro address addressNonneg notHdr apart
    rw [back] at apart
    exact ⟨outside address addressNonneg notHdr, frame address addressNonneg apart⟩

theorem lengthTables (s : Nat) (not29 : s ≠ 29) :
    0 ≤ StaticMemory.lengthBits.getD s 0 ∧ StaticMemory.lengthBits.getD s 0 ≤ 5 ∧
      0 ≤ StaticMemory.lengthBase.getD s 0 ∧ StaticMemory.lengthBase.getD s 0 ≤ 258 := by
  by_cases small : s < 30
  · have all : ∀ s : Nat, s < 30 → s ≠ 29 →
        0 ≤ StaticMemory.lengthBits.getD s 0 ∧ StaticMemory.lengthBits.getD s 0 ≤ 5 ∧
          0 ≤ StaticMemory.lengthBase.getD s 0 ∧ StaticMemory.lengthBase.getD s 0 ≤ 258 := by
      decide
    exact all s small not29
  · have bits : StaticMemory.lengthBits.length = 30 := rfl
    have base : StaticMemory.lengthBase.length = 30 := rfl
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show StaticMemory.lengthBits.length ≤ s by omega),
      List.getElem?_eq_none (show StaticMemory.lengthBase.length ≤ s by omega), Option.getD_none]
    decide

theorem distTables (s : Nat) :
    0 ≤ StaticMemory.distBits.getD s 0 ∧ StaticMemory.distBits.getD s 0 ≤ 13 := by
  by_cases small : s < 30
  · have all : ∀ s : Nat, s < 30 →
        0 ≤ StaticMemory.distBits.getD s 0 ∧ StaticMemory.distBits.getD s 0 ≤ 13 := by
      decide
    exact all s small
  · have bits : StaticMemory.distBits.length = 30 := rfl
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show StaticMemory.distBits.length ≤ s by omega), Option.getD_none]
    decide

theorem hdrAdvance_trans {first second third : Hdr} (left : HdrAdvance first second)
    (right : HdrAdvance second third) : HdrAdvance first third := by
  unfold HdrAdvance HdrSane at *
  omega

/-- What a step ending with `putHdr mid d newh` gives, the frame in one piece. -/
theorem conclude {d : Int} {contents mid : List Int} {newh : Hdr}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length)
    (advance : HdrAdvance (hdrOf contents d) newh) (len : mid.length = contents.length)
    (frame : ∀ address : Int, 0 ≤ address →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < newh.dest) →
      cell mid address = cell contents address) :
    Advance d contents (putHdr mid d newh) ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr mid d newh) d).dest) →
        cell (putHdr mid d newh) address = cell contents address) := by
  obtain ⟨advance', frame'⟩ := putHdr_frame nonneg fits advance len frame
  refine ⟨advance', fun address addressNonneg notHdr apart => ?_⟩
  obtain ⟨first, second⟩ := frame' address addressNonneg notHdr apart
  rw [first, second]

/-- A step that only puts back an advanced header with the same `dest`. -/
theorem concludeDone {d : Int} {contents : List Int} {newh : Hdr}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length)
    (advance : HdrAdvance (hdrOf contents d) newh) :
    Advance d contents (putHdr contents d newh) ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr contents d newh) d).dest) →
        cell (putHdr contents d newh) address = cell contents address) :=
  conclude nonneg fits advance rfl (fun _ _ _ => rfl)

theorem blockStepM_advance {lt dt : Huff} {d : Int} {contents : List Int} {step : BlockStep}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart))
    (stepped : blockStepM lt dt d contents = some step) :
    Advance d contents step.contents ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf step.contents d).dest) →
        cell step.contents address = cell contents address) ∧
      (∀ result final, step = .done result final →
        result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) := by
  have destNonneg : 0 ≤ (hdrOf contents d).dest := by
    unfold IntermediateSpecs.Valid at destIn; unfold HdrSane at sane; omega
  unfold blockStepM at stepped
  split at stepped
  · cases stepped
  rename_i sym h1 decoded
  obtain ⟨adv1, dest1, symLo, symHi⟩ := decodeSymM_advance sane decoded
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
      fun _ _ eq => by cases eq; simp⟩
  split at stepped
  · split at stepped
    · cases stepped
      exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
        fun _ _ eq => by cases eq; simp⟩
    · rename_i room
      cases stepped
      have adv : HdrAdvance (hdrOf contents d) { h1 with dest := h1.dest + 1 } := by
        unfold HdrAdvance HdrSane at *; simp only; omega
      have both := conclude (mid := setCell contents h1.dest (BV.norm 8 sym)) nonneg fits adv
        (by simp [setCell]) (by
          intro address addressNonneg apart
          simp only [cell, setCell]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
          have : h1.dest.toNat ≠ address.toNat := by simp only at apart; omega
          simp [this])
      exact ⟨both.1, both.2, fun _ _ eq => by cases eq⟩
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
      fun _ _ eq => by cases eq; simp⟩
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
      fun _ _ eq => by cases eq; simp⟩
  rename_i checks
  extract_lets s at stepped
  have hs : (sint32 (BV.binaryTotal 32 .sub sym 257)).toNat = s := rfl
  clear_value s
  have sNot29 : s ≠ 29 := by
    intro is29
    apply checks
    have value : sint32 (BV.binaryTotal 32 .sub sym 257) = 29 := by
      have := Int.toNat_of_nonneg (a := sint32 (BV.binaryTotal 32 .sub sym 257))
      omega
    have lt29 : ∀ x : Int, sint32 x = 29 → BV.relation 32 .slt 28 x = true := by
      intro x hx; bv_omega
    simp only [lt29 _ value, Bool.or_true, Bool.true_or]
  obtain ⟨numLo, numHi, baseLo, baseHi⟩ := lengthTables s sNot29
  have sane1 : HdrSane h1 := adv1.2.2.2.2.2
  obtain ⟨adv2, dest2, range2⟩ := getbitsBaseM_advance (contents := contents) sane1 numLo
    (by omega) (base := StaticMemory.lengthBase.getD s 0)
  have pow : (2 : Int) ^ (StaticMemory.lengthBits.getD s 0).toNat ≤ 32 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide)
      (show (StaticMemory.lengthBits.getD s 0).toNat ≤ 5 by omega)
    have cast : (2 : Int) ^ (StaticMemory.lengthBits.getD s 0).toNat =
        ((2 ^ (StaticMemory.lengthBits.getD s 0).toNat : Nat) : Int) := by simp
    omega
  obtain ⟨lengthLo, lengthHi⟩ := range2 baseLo (by omega)
  split at stepped
  rename_i length h2 got2
  rw [got2] at adv2 dest2 lengthLo lengthHi
  simp only at adv2 dest2 lengthLo lengthHi
  have sintLength : sint32 length = length := by rw [sint32_eq]; omega
  have adv12 := hdrAdvance_trans adv1 adv2
  split at stepped
  · cases stepped
  rename_i dist h3 decoded3
  obtain ⟨adv3, dest3, distLo, distHi⟩ := decodeSymM_advance adv2.2.2.2.2.2 decoded3
  have adv13 := hdrAdvance_trans adv12 adv3
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv13).1, (concludeDone nonneg fits adv13).2,
      fun _ _ eq => by cases eq; simp⟩
  obtain ⟨dnumLo, dnumHi⟩ := distTables (sint32 dist).toNat
  obtain ⟨adv4, dest4, -⟩ := getbitsBaseM_advance (contents := contents) adv3.2.2.2.2.2 dnumLo
    (by omega) (base := StaticMemory.distBase.getD (sint32 dist).toNat 0)
  split at stepped
  rename_i offs h4 got4
  rw [got4] at adv4 dest4
  simp only at adv4 dest4
  have adv14 := hdrAdvance_trans adv13 adv4
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv14).1, (concludeDone nonneg fits adv14).2,
      fun _ _ eq => by cases eq; simp⟩
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv14).1, (concludeDone nonneg fits adv14).2,
      fun _ _ eq => by cases eq; simp⟩
  rename_i room
  cases stepped
  rw [sintLength] at room ⊢
  have destEq : h4.dest = (hdrOf contents d).dest := by omega
  have adv : HdrAdvance (hdrOf contents d) { h4 with dest := h4.dest + length } := by
    unfold HdrAdvance HdrSane at *; simp only; omega
  obtain ⟨copyLen, copyFrame⟩ := copyMatchM_frame (contents := contents) (offs := offs)
    (length := length) (show 0 ≤ h4.dest by omega)
  rw [sintLength] at copyFrame
  have both := conclude nonneg fits adv copyLen (by
    intro address addressNonneg apart
    apply copyFrame address addressNonneg
    simp only at apart; omega)
  exact ⟨both.1, both.2, fun _ _ eq => by cases eq⟩

end Facts_BlockStepMAdvance_
export Facts_BlockStepMAdvance_ (blockStepM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlockRunAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem blockRun_advance {lt dt : Huff} {d : Int} {contents final : List Int} {result : Int}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart))
    (run : BlockRun lt dt d contents result final) :
    Advance d contents final ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf final d).dest) →
        cell final address = cell contents address) ∧
      (result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) := by
  induction run with
  | done stepped =>
      obtain ⟨adv, frame, codes⟩ := blockStepM_advance nonneg fits sane destIn stepped
      exact ⟨adv, frame, codes _ _ rfl⟩
  | @next contents middle result final stepped _ ih =>
      obtain ⟨adv, frame, _⟩ := blockStepM_advance nonneg fits sane destIn stepped
      have adv' := adv
      obtain ⟨len, ⟨_, _, ds, de, dst, sane'⟩, _⟩ := adv'
      simp only [BlockStep.contents] at adv frame len ds de dst sane'
      have fits' : d + Data.size ≤ middle.length := by omega
      have destIn' : Valid middle (hdrOf middle d).destStart
          ((hdrOf middle d).destEnd - (hdrOf middle d).destStart) := by
        obtain ⟨v1, v2, v3⟩ := destIn
        exact ⟨by omega, by omega, by rw [ds, de, len]; exact v3⟩
      obtain ⟨adv2, frame2, codes⟩ := ih fits' sane' destIn'
      have dst2 := adv2.2.1.2.2.2.2.1
      refine ⟨Support.advance_trans adv adv2, ?_, codes⟩
      intro address nonneg' outsideHdr outside
      rw [frame2 address nonneg' outsideHdr (by omega), frame address nonneg' outsideHdr (by omega)]

end Facts_BlockRunAdvance_
export Facts_BlockRunAdvance_ (blockRun_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BuildTreeM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

namespace BuildTreeMFacts

theorem norm_eq (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem relation_eq (width : Nat) (left right : Int) :
    BV.relation width .eq left right = decide (left % 2 ^ width = right % 2 ^ width) := by
  have hpos : (0 : Int) < 2 ^ width := Int.pow_pos (by decide)
  have hne : (2 ^ width : Int) ≠ 0 := Int.ne_of_gt hpos
  unfold BV.relation
  have key : BitVec.ofInt width left = BitVec.ofInt width right ↔
      left % 2 ^ width = right % 2 ^ width := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofInt] at this
      have h1 := Int.emod_nonneg left hne
      have h2 := Int.emod_nonneg right hne
      push_cast at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt]
      push_cast
      rw [h]
  show (BitVec.ofInt width left == BitVec.ofInt width right) = _
  by_cases hc : left % 2 ^ width = right % 2 ^ width
  · simp [key.mpr hc, hc]
  · simp only [hc, decide_false]
    simpa using fun h => hc (key.mp h)

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := by
  bv_omega

theorem binaryTotal_add (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_sub (width : Nat) (left right : Int) :
    BV.binaryTotal width .sub left right = (left - right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_mul (width : Nat) (left right : Int) :
    BV.binaryTotal width .mul left right = left * right % 2 ^ width := by
  bv_omega

theorem small_mod {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : v % 2 ^ w = v :=
  Int.emod_eq_of_lt h0 h1

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (init : β), P init → (∀ acc x, P acc → P (f acc x)) → P (l.foldl f init)
  | [], _, h0, _ => h0
  | x :: l, init, h0, step => foldl_inv P f l (f init x) (step init x h0) step

theorem sum_nonneg : ∀ (l : List Int), (∀ k, 0 ≤ l.getD k 0) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: l, h => by
      have ha := h 0
      have hl := sum_nonneg l (fun k => by simpa using h (k + 1))
      simp at ha ⊢; omega

theorem getD_le_sum : ∀ (l : List Int), (∀ k, 0 ≤ l.getD k 0) → ∀ k, l.getD k 0 ≤ l.sum
  | [], _, k => by simp
  | a :: l, h, k => by
      have ha : 0 ≤ a := by simpa using h 0
      have hl := sum_nonneg l (fun k => by simpa using h (k + 1))
      have hn : ∀ k, 0 ≤ l.getD k 0 := fun k => by simpa using h (k + 1)
      cases k with
      | zero => simp at ha ⊢; omega
      | succ k =>
          have := getD_le_sum l hn k
          simp only [List.getD_cons_succ, List.sum_cons] at this ⊢; omega

theorem sum_set : ∀ (l : List Int) (k : Nat) (v : Int), k < l.length →
    (l.set k v).sum = l.sum - l.getD k 0 + v
  | [], _, _, h => by simp at h
  | a :: l, 0, v, _ => by simp; omega
  | a :: l, k + 1, v, h => by
      have := sum_set l k v (by simpa using h)
      simp [this]; omega

theorem sum_range_getD : ∀ (l : List Int),
    ((List.range l.length).map (fun k => l.getD k 0)).sum = l.sum
  | [] => by simp
  | a :: l => by
      have ih := sum_range_getD l
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
        List.sum_cons]
      have : ((fun k => (a :: l).getD k 0) ∘ Nat.succ) = fun k => l.getD k 0 := by
        funext k; simp
      rw [this, ih]; simp

theorem getD_add_le_sum (l : List Int) (h : ∀ k, 0 ≤ l.getD k 0) (i j : Nat) (ne : i ≠ j) :
    l.getD i 0 + l.getD j 0 ≤ l.sum := by
  by_cases hi : i < l.length
  · have hs := sum_set l i 0 hi
    have hn : ∀ k, 0 ≤ (l.set i 0).getD k 0 := by
      intro k
      by_cases hk : i = k
      · subst hk; simp [List.getD_eq_getElem?_getD, hi]
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hk] using h k
    have := getD_le_sum _ hn j
    have hj : (l.set i 0).getD j 0 = l.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne ne]
    omega
  · have : l.getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]
    have := getD_le_sum l h j
    omega

def CountInv (n : Nat) (counts : List Int) (maxSym : Int) : Prop :=
  counts.length = 16 ∧ (∀ k, 0 ≤ counts.getD k 0) ∧ counts.getD 0 0 = 0 ∧ counts.sum ≤ n ∧
    (maxSym = 4294967295 ∨ (0 ≤ maxSym ∧ maxSym < n)) ∧ (maxSym ≠ 4294967295 → 1 ≤ counts.sum)

theorem countsM_inv (lengths : List Int) (num : Nat) (hnum : num ≤ 288)
    (small : ∀ i, i < num → lenAt lengths i ≤ 15) :
    ∀ n, n ≤ num → ∀ counts maxSym,
      (List.range n).foldl (countStepM lengths) (some (List.replicate 16 0, BV.norm 32 (-1))) =
        some (counts, maxSym) → CountInv n counts maxSym := by
  intro n
  induction n with
  | zero =>
      intro _ counts maxSym h
      simp only [List.range_zero, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, ?_, ?_, by simp, Or.inl (by rw [norm_eq]; decide), ?_⟩
      · intro k; simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
      · simp
      · intro hne; exact absurd (by rw [norm_eq]; decide) hne
  | succ n ih =>
      intro hn counts maxSym h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases hacc : (List.range n).foldl (countStepM lengths)
          (some (List.replicate 16 0, BV.norm 32 (-1))) with
      | none => rw [hacc] at h; simp [countStepM] at h
      | some acc =>
        obtain ⟨c, m⟩ := acc
        obtain ⟨hlen, hnn, h0, hsum, hm, hm1⟩ := ih (by omega) c m hacc
        rw [hacc] at h
        have hl0 : 0 ≤ lenAt lengths n := by
          unfold lenAt; rw [norm_eq]; exact Int.emod_nonneg _ (by decide)
        have hl15 := small n (by omega)
        simp only [countStepM] at h
        split at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hlen, hnn, h0, by omega, ?_, hm1⟩
            rcases hm with hm | hm
            · exact Or.inl hm
            · exact Or.inr ⟨hm.1, by omega⟩
          · rename_i hne
            rw [relation_eq] at hne
            have hl1 : lenAt lengths n ≠ 0 := by intro e; rw [e] at hne; simp at hne
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hk : (lenAt lengths n).toNat < c.length := by omega
            have hck := getD_le_sum c hnn (lenAt lengths n).toNat
            have hc0 := hnn (lenAt lengths n).toNat
            have hval : BV.binaryTotal 16 .add (BV.norm 16 (c.getD (lenAt lengths n).toNat 0)) 1 =
                c.getD (lenAt lengths n).toNat 0 + 1 := by
              rw [binaryTotal_add, norm_eq, small_mod hc0 (by omega),
                small_mod (by omega) (by omega)]
            rw [hval]
            have hs := sum_set c (lenAt lengths n).toNat (c.getD (lenAt lengths n).toNat 0 + 1) hk
            have hsn := sum_nonneg c hnn
            have hmn : BV.norm 32 (n : Int) = n := by
              rw [norm_eq]; exact small_mod (by omega) (by omega)
            rw [hmn]
            refine ⟨by simp [hlen], ?_, ?_, by omega, Or.inr ⟨by omega, by omega⟩, fun _ => by omega⟩
            · intro k
              by_cases e : (lenAt lengths n).toNat = k
              · subst e
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]
                rw [List.getD_eq_getElem?_getD] at hc0
                omega
              · simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne e] using hnn k
            · have e : (lenAt lengths n).toNat ≠ 0 := by omega
              simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne e] using h0
        · simp at h

theorem count_nonneg (h : Huff) (l : Nat) : 0 ≤ h.count l := by
  unfold Huff.count; rw [norm_eq]; exact Int.emod_nonneg _ (by decide)

theorem kraftLeft_le (h : Huff) : ∀ l, kraftLeft h l ≤ ((2 ^ l : Nat) : Int)
  | 0 => by simp [kraftLeft]
  | l + 1 => by
      have ih := kraftLeft_le h l
      have hc := count_nonneg h (l + 1)
      simp only [kraftLeft]
      rw [Nat.pow_succ]
      generalize 2 ^ l = P at *
      push_cast
      omega

theorem kraftLeft_le15 (h : Huff) (l : Nat) (hl : l ≤ 15) : kraftLeft h l ≤ 32768 := by
  have h1 := kraftLeft_le h l
  have h2 : 2 ^ l ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hl
  generalize 2 ^ l = P at *
  have : (P : Int) ≤ 32768 := by simp at h2; omega
  omega

def offStep (counts : List Int) (acc : Option (Int × Int × List Int)) (i : Nat) :
    Option (Int × Int × List Int) :=
  match acc with
  | none => none
  | some (available, numCodes, offs) =>
      let used := BV.norm 16 (counts.getD i 0)
      if BV.relation 32 .ult available used then none
      else
        some (BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub available used),
          BV.binaryTotal 32 .add numCodes used, offs.set i (BV.norm 16 numCodes))

theorem offsetsM_eq (counts : List Int) :
    offsetsM counts = (List.range 16).foldl (offStep counts) (some (1, 0, List.replicate 16 0)) :=
  rfl

theorem offsets_inv (h : Huff) (counts : List Int) (hc : h.counts = counts)
    (nonneg : ∀ k, 0 ≤ counts.getD k 0) (bnd : ∀ k, counts.getD k 0 ≤ 288)
    (c0 : counts.getD 0 0 = 0) :
    ∀ n, n ≤ 15 → ∀ a nc offs,
      (List.range (n + 1)).foldl (offStep counts) (some (1, 0, List.replicate 16 0)) =
        some (a, nc, offs) →
      a = 2 * kraftLeft h n ∧ nc = ((List.range (n + 1)).map (fun k => counts.getD k 0)).sum ∧
        0 ≤ nc ∧ nc ≤ 288 * (n + 1) ∧ (∀ l, l ≤ n → 0 ≤ kraftLeft h l) := by
  intro n
  induction n with
  | zero =>
      intro _ a nc offs H
      have c0' : counts[0]?.getD 0 = 0 := by simpa [List.getD_eq_getElem?_getD] using c0
      simp [offStep, c0', norm_eq, relation_ult, binaryTotal_mul, binaryTotal_sub,
        binaryTotal_add] at H
      obtain ⟨rfl, rfl, rfl⟩ := H
      refine ⟨by simp [kraftLeft], by simp [c0'], by omega, by omega, ?_⟩
      intro l hl
      have : l = 0 := by omega
      subst this; simp [kraftLeft]
  | succ n ih =>
      intro hn a nc offs H
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at H
      cases hacc : (List.range (n + 1)).foldl (offStep counts)
          (some (1, 0, List.replicate 16 0)) with
      | none => rw [hacc] at H; simp [offStep] at H
      | some acc =>
        obtain ⟨a0, nc0, offs0⟩ := acc
        obtain ⟨ha, hnc, hnc0, hnc1, hK⟩ := ih (by omega) a0 nc0 offs0 hacc
        rw [hacc] at H
        have hu0 := nonneg (n + 1)
        have hu1 := bnd (n + 1)
        have hu : BV.norm 16 (counts.getD (n + 1) 0) = counts.getD (n + 1) 0 := by
          rw [norm_eq]; exact small_mod hu0 (by omega)
        have hcnt : h.count (n + 1) = counts.getD (n + 1) 0 := by
          unfold Huff.count; rw [hc, hu]
        have hKb := kraftLeft_le15 h n (by omega)
        have hK0 := hK n (by omega)
        simp only [offStep, hu] at H
        split at H
        · simp at H
        · rename_i hnot
          rw [relation_ult] at hnot
          simp only [decide_eq_true_eq] at hnot
          rw [small_mod (by omega) (by omega), small_mod hu0 (by omega)] at hnot
          simp only [Option.some.injEq, Prod.mk.injEq] at H
          obtain ⟨rfl, rfl, rfl⟩ := H
          rw [binaryTotal_mul, binaryTotal_sub, binaryTotal_add,
            small_mod (v := a0 - counts.getD (n + 1) 0) (by omega) (by omega),
            small_mod (by omega) (by omega), small_mod (by omega) (by omega)]
          have hk1 : kraftLeft h (n + 1) = 2 * kraftLeft h n - h.count (n + 1) := rfl
          refine ⟨by omega, ?_, by omega, by omega, ?_⟩
          · rw [List.range_succ, List.map_append, List.sum_append, ← hnc]; simp
          · intro l hl
            by_cases e : l = n + 1
            · subst e; omega
            · exact hK l (by omega)

theorem fillM_length (lengths : List Int) (num : Nat) (offs symbols : List Int) :
    (fillM lengths num offs symbols).2.length = symbols.length := by
  unfold fillM
  apply foldl_inv (fun acc : List Int × List Int => acc.2.length = symbols.length)
  · rfl
  · intro acc x h
    unfold fillStepM
    dsimp only
    split
    · exact h
    · simp [h]

theorem sint32_minus_one : sint32 4294967295 = -1 := by
  unfold sint32; rw [norm_eq]; rfl

theorem sint32_small {m : Int} (h0 : 0 ≤ m) (h1 : m < 288) : sint32 m = m := by
  unfold sint32; rw [norm_eq, small_mod (by omega) (by omega)]; omega

theorem ok_ne_error : TINF_OK ≠ TINF_DATA_ERROR := by decide

end BuildTreeMFacts

open BuildTreeMFacts in
theorem buildTreeM_facts {t t' : Huff} {lengths : List Int} {num result : Int}
    (sized : t.WellSized) (low : 0 ≤ num) (high : num ≤ 288)
    (small : ∀ i, i < num.toNat → lenAt lengths i ≤ 15)
    (built : buildTreeM t lengths num = some (result, t')) :
    (result = TINF_OK ∨ result = TINF_DATA_ERROR) ∧ t'.WellSized ∧
      (result = TINF_OK → -1 ≤ t'.maxSymValue ∧ t'.maxSymValue < num ∧
        (BV.relation 32 .eq (BV.norm 32 t'.maxSym) (BV.norm 32 (-1)) = false → Decodable t')) := by
  have hnum : num.toNat ≤ 288 := by omega
  unfold buildTreeM at built
  split at built
  case isFalse => exact absurd built (by simp)
  cases hc : countsM lengths num.toNat with
  | none => rw [hc] at built; simp at built
  | some cm =>
    obtain ⟨counts, maxSym⟩ := cm
    rw [hc] at built
    obtain ⟨hlen, hnn, h0, hsum, hm, hm1⟩ :=
      countsM_inv lengths num.toNat hnum small num.toNat (Nat.le_refl _) counts maxSym hc
    have hbnd : ∀ k, counts.getD k 0 ≤ 288 := fun k => by
      have := getD_le_sum counts hnn k; omega
    have hms : -1 ≤ sint32 maxSym ∧ sint32 maxSym < num := by
      rcases hm with hm | hm
      · rw [hm, sint32_minus_one]; omega
      · rw [sint32_small hm.1 (by omega)]; omega
    have hrel : BV.relation 32 .eq (BV.norm 32 maxSym) (BV.norm 32 (-1)) = false →
        1 ≤ counts.sum := by
      intro e
      apply hm1
      intro e'
      rw [e'] at e
      revert e
      decide
    have syms : ∀ offs, (fillM lengths num.toNat offs t.symbols).2.length = 288 := by
      intro offs; rw [fillM_length]; exact sized.2
    have hsum16 : ((List.range 16).map (fun k => counts.getD k 0)).sum = counts.sum := by
      rw [← hlen]; exact sum_range_getD counts
    simp only at built
    cases ho : offsetsM counts with
    | none =>
        rw [ho] at built
        simp only [Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨rfl, rfl⟩ := built
        exact ⟨Or.inr rfl, ⟨hlen, sized.2⟩, fun e => absurd e ok_ne_error.symm⟩
    | some o =>
      obtain ⟨avail, nc, offs⟩ := o
      rw [ho] at built
      simp only at built
      let t2 : Huff := ⟨counts, (fillM lengths num.toNat offs t.symbols).2, maxSym⟩
      obtain ⟨ha, hnc, hnc0, _, hK⟩ :=
        offsets_inv t2 counts rfl hnn hbnd h0 15 (by omega) avail nc offs
          (by rw [← offsetsM_eq]; exact ho)
      have hncs : nc = counts.sum := by rw [hnc, hsum16]
      have hKb := kraftLeft_le15 t2 15 (by omega)
      split at built
      · simp only [Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨rfl, rfl⟩ := built
        exact ⟨Or.inr rfl, ⟨hlen, sized.2⟩, fun e => absurd e ok_ne_error.symm⟩
      · rename_i hcheck
        simp only [buildCheckFails, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          not_or, not_and] at hcheck
        obtain ⟨hc1, hc2⟩ := hcheck
        rw [relation_ult, relation_ult, small_mod (by omega) (by omega),
          small_mod (by omega) (by omega)] at hc1
        rw [relation_eq, relation_eq, small_mod (by omega) (by omega), norm_eq,
          small_mod (hnn 1) (by have := hbnd 1; omega)] at hc2
        simp only [decide_eq_true_eq] at hc1 hc2
        have hK15 := hK 15 (by omega)
        have hc1' : nc ≤ 1 ∨ avail = 0 := by
          by_cases e : 1 < nc
          · right
            have := hc1 (by omega)
            omega
          · left; omega
        split at built
        · rename_i hone
          rw [relation_eq, small_mod (by omega) (by omega)] at hone
          simp only [decide_eq_true_eq] at hone
          have hc1v : counts.getD 1 0 = 1 := by
            have := hc2 (by omega)
            simp only [decide_eq_false_iff_not, Classical.not_not] at this
            have := hnn 1
            have := hbnd 1
            omega
          have hz : ∀ k, k ≠ 1 → counts.getD k 0 = 0 := by
            intro k hk
            have := getD_add_le_sum counts hnn k 1 hk
            have := hnn k
            omega
          simp only [Option.some.injEq, Prod.mk.injEq] at built
          obtain ⟨rfl, rfl⟩ := built
          have hcnt : ∀ l, (singleCodeM t2).count l = if l = 1 then 2 else 0 := by
            intro l
            show BV.norm 16 ((counts.set 1 2).getD l 0) = _
            by_cases e : l = 1
            · subst e
              simp [List.getD_eq_getElem?_getD, hlen]
              rw [norm_eq]; rfl
            · rw [if_neg e]
              have := hz l e
              rw [List.getD_eq_getElem?_getD] at this
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), this, norm_eq]
              rfl
          have hkr : ∀ l, kraftLeft (singleCodeM t2) l = if l = 0 then 1 else 0 := by
            intro l
            induction l with
            | zero => rfl
            | succ l ih =>
                rcases l with _ | l
                · simp [kraftLeft, hcnt]
                · simp only [kraftLeft] at ih ⊢
                  rw [ih, hcnt]
                  simp
          refine ⟨Or.inl rfl, ⟨by simp [singleCodeM, hlen], by simp [singleCodeM, syms]⟩,
            fun _ => ⟨hms.1, hms.2, fun _ => ?_⟩⟩
          refine ⟨fun l _ => by rw [hkr]; split <;> omega, by rw [hkr]; rfl, ?_⟩
          show ((List.range 15).map fun l => (singleCodeM t2).count (l + 1)).sum ≤ 288
          rw [List.map_congr_left (fun l _ => hcnt (l + 1))]
          simp [List.range_succ]
        · rename_i hone
          rw [relation_eq, small_mod (by omega) (by omega)] at hone
          simp only [decide_eq_true_eq] at hone
          simp only [Option.some.injEq, Prod.mk.injEq] at built
          obtain ⟨rfl, rfl⟩ := built
          refine ⟨Or.inl rfl, ⟨hlen, syms offs⟩, fun _ => ⟨hms.1, hms.2, fun e => ?_⟩⟩
          have h1 := hrel e
          have havail : avail = 0 := by omega
          have hz : kraftLeft t2 15 = 0 := by omega
          refine ⟨hK, hz, ?_⟩
          have hmap : (List.range 15).map (fun l => t2.count (l + 1)) =
              (List.range 15).map (fun l => counts.getD (l + 1) 0) := by
            apply List.map_congr_left
            intro l _
            show BV.norm 16 (counts.getD (l + 1) 0) = _
            rw [norm_eq, small_mod (hnn _) (by have := hbnd (l + 1); omega)]
          rw [hmap]
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons] at hsum16
          have : ((fun k => counts.getD k 0) ∘ Nat.succ) = fun l => counts.getD (l + 1) 0 := rfl
          rw [this] at hsum16
          omega

end Facts_BuildTreeM_
export Facts_BuildTreeM_ (buildTreeM_facts)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeTreesM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem norm_eq32 (value : Int) : BV.norm 32 value = value % 4294967296 :=
  norm_eqw 32 value

theorem norm_eq8 (value : Int) : BV.norm 8 value = value % 256 :=
  norm_eqw 8 value

theorem rel_eq32 (a b : Int) :
    BV.relation 32 .eq a b = decide (a % 4294967296 = b % 4294967296) := by
  bv_omega

theorem rel_slt32 (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .slt left right = decide (left < right) := by
  bv_omega

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h := by
  unfold HdrAdvance; exact ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem hdrAdvance_trans {h1 h2 h3 : Hdr} (a : HdrAdvance h1 h2) (b : HdrAdvance h2 h3) :
    HdrAdvance h1 h3 := by
  unfold HdrAdvance at *
  obtain ⟨a1, a2, a3, a4, a5, _⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  exact ⟨by rw [b1, a1], by omega, by rw [b3, a3], by rw [b4, a4], by omega, b6⟩

theorem hdrAdvance_sane {h1 h2 : Hdr} (a : HdrAdvance h1 h2) : HdrSane h2 := a.2.2.2.2.2

/-- Every length is in `[0, 15]`. -/
def Small (l : List Int) : Prop := ∀ x ∈ l, 0 ≤ x ∧ x ≤ 15

theorem small_set {l : List Int} (s : Small l) (i : Nat) {v : Int} (v0 : 0 ≤ v)
    (v1 : v ≤ 15) : Small (l.set i v) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | hx
  · exact s x hx
  · subst hx; exact ⟨v0, v1⟩

theorem small_take {l : List Int} (s : Small l) (n : Nat) : Small (l.take n) :=
  fun x hx => s x (List.mem_of_mem_take hx)

theorem small_drop {l : List Int} (s : Small l) (n : Nat) : Small (l.drop n) :=
  fun x hx => s x (List.mem_of_mem_drop hx)

theorem getD_small {l : List Int} (s : Small l) (i : Nat) :
    0 ≤ l.getD i 0 ∧ l.getD i 0 ≤ 15 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp
  | some x => simpa using s x (List.mem_of_getElem? hx)

theorem lenAt_small {l : List Int} (s : Small l) (i : Nat) :
    0 ≤ lenAt l i ∧ lenAt l i ≤ 15 := by
  have := getD_small s i
  unfold lenAt
  rw [norm_eq8, Int.emod_eq_of_lt (by omega) (by omega)]
  exact this

theorem small_replicate (n : Nat) : Small (List.replicate n 0) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  decide

theorem codeLengths_facts (contents : List Int) :
    ∀ (l : List Nat) (h : Hdr) (lengths : List Int), HdrSane h → Small lengths →
      HdrAdvance h (l.foldl (codeLengthStepM contents) (h, lengths)).1 ∧
        (l.foldl (codeLengthStepM contents) (h, lengths)).1.dest = h.dest ∧
        Small (l.foldl (codeLengthStepM contents) (h, lengths)).2
  | [], h, lengths, sane, small => ⟨hdrAdvance_refl sane, rfl, small⟩
  | i :: l, h, lengths, sane, small => by
      obtain ⟨a1, a2, a3, a4⟩ := getbitsM_advance (contents := contents) (num := 3) sane
        (by decide) (by decide)
      have e : BV.norm 8 (getbitsM contents h 3).1 = (getbitsM contents h 3).1 := by
        rw [norm_eq8]; exact Int.emod_eq_of_lt a3 (by simp at a4; omega)
      have small' : Small (codeLengthStepM contents (h, lengths) i).2 := by
        simp only [codeLengthStepM]
        rw [e]
        exact small_set small _ a3 (by simp at a4; omega)
      obtain ⟨b1, b2, b3⟩ := codeLengths_facts contents l _ _ (hdrAdvance_sane a1) small'
      exact ⟨hdrAdvance_trans a1 b1, b2.trans a2, b3⟩

theorem repeat_small (num value : Int) (v0 : 0 ≤ value) (v1 : value ≤ 15) :
    ∀ (l : List Nat) (lengths : List Int), Small lengths →
      Small (l.foldl (fun acc j => acc.set (num.toNat + j) (BV.norm 8 value)) lengths)
  | [], _, small => small
  | j :: l, lengths, small => by
      have e : BV.norm 8 value = value := by
        rw [norm_eq8]; exact Int.emod_eq_of_lt v0 (by omega)
      simp only [List.foldl_cons]
      apply repeat_small num value v0 v1 l
      rw [e]
      exact small_set small _ v0 v1

theorem repeatLengthsM_small {lengths : List Int} (small : Small lengths) (num length value : Int)
    (v0 : 0 ≤ value) (v1 : value ≤ 15) : Small (repeatLengthsM lengths num length value) :=
  repeat_small num value v0 v1 _ lengths small

theorem countsM_maxSym (lengths : List Int) :
    ∀ (k : Nat) {counts : List Int} {m : Int}, countsM lengths k = some (counts, m) →
      (∀ i, i < k → lenAt lengths i = 0) ∨ ∃ j : Nat, j < k ∧ m = BV.norm 32 (j : Int)
  | 0, _, _, _ => Or.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | k + 1, counts, m, hc => by
      unfold countsM at hc
      rw [List.range_succ, List.foldl_append] at hc
      simp only [List.foldl_cons, List.foldl_nil] at hc
      rcases hprev : (List.range k).foldl (countStepM lengths)
          (some (List.replicate 16 0, BV.norm 32 (-1))) with _ | ⟨c0, m0⟩
      · rw [hprev] at hc; simp [countStepM] at hc
      · rw [hprev] at hc
        have ih := countsM_maxSym lengths k (counts := c0) (m := m0) hprev
        simp only [countStepM] at hc
        have l0 : 0 ≤ lenAt lengths k := by unfold lenAt; rw [norm_eq8]; omega
        have l1 : lenAt lengths k < 256 := by unfold lenAt; rw [norm_eq8]; omega
        split at hc
        · split at hc
          · rename_i h2
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨_, rfl⟩ := hc
            rw [rel_eq32] at h2
            simp at h2
            have z : lenAt lengths k = 0 := by omega
            rcases ih with h | ⟨j, hj, e⟩
            · left; intro i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
              · exact h i hi
              · rw [hi]; exact z
            · right; exact ⟨j, by omega, e⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨_, rfl⟩ := hc
            right; exact ⟨k, by omega, rfl⟩
        · simp at hc

theorem buildTreeM_maxSym {t t' : Huff} {lengths : List Int} {num : Int}
    (low : 0 ≤ num) (high : num ≤ 288) (built : buildTreeM t lengths num = some (TINF_OK, t'))
    (nz : ∃ i, i < num.toNat ∧ lenAt lengths i ≠ 0) :
    BV.relation 32 .eq (BV.norm 32 t'.maxSym) (BV.norm 32 (-1)) = false := by
  unfold buildTreeM at built
  split at built
  · rcases hc : countsM lengths num.toNat with _ | ⟨counts, m⟩
    · rw [hc] at built; simp at built
    · rw [hc] at built
      have hm : t'.maxSym = m := by
        simp only at built
        split at built
        · simp [TINF_OK, TINF_DATA_ERROR] at built
        · split at built
          · simp [TINF_OK, TINF_DATA_ERROR] at built
          · split at built
            · simp only [Option.some.injEq, Prod.mk.injEq] at built
              rw [← built.2]; rfl
            · simp only [Option.some.injEq, Prod.mk.injEq] at built
              rw [← built.2]
      rcases countsM_maxSym lengths num.toNat hc with h | ⟨j, hj, e⟩
      · obtain ⟨i, hi, hne⟩ := nz
        exact absurd (h i hi) hne
      · rw [hm, e, rel_eq32, norm_eq32, norm_eq32, norm_eq32]
        simp
        omega
  · simp at built

theorem head_facts {contents : List Int} {h : Hdr} {lt : Huff}
    {r : Sum (Int × Hdr × Huff) (Hdr × Int × Int × List Int × Huff)}
    (sane : HdrSane h) (ltSized : lt.WellSized) (head : decodeTreesHeadM contents h lt = some r) :
    match r with
    | .inl (res, h', lt') => HdrAdvance h h' ∧ h'.dest = h.dest ∧ res = TINF_DATA_ERROR ∧ lt'.WellSized
    | .inr (h', hlit, hdist, lengths, lt') =>
        HdrAdvance h h' ∧ h'.dest = h.dest ∧ 257 ≤ hlit ∧ hlit < 289 ∧ 1 ≤ hdist ∧ hdist < 33 ∧
          Small lengths ∧ lt'.WellSized ∧ 0 ≤ BV.norm 32 lt'.maxSym ∧ BV.norm 32 lt'.maxSym ≤ 18 := by
  unfold decodeTreesHeadM at head
  obtain ⟨a1, a2, a3⟩ := getbitsBaseM_advance (contents := contents) (num := 5) (base := 257) sane
    (by decide) (by decide)
  obtain ⟨b1, b2, b3⟩ := getbitsBaseM_advance (contents := contents) (num := 5) (base := 1)
    (hdrAdvance_sane a1) (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := getbitsBaseM_advance (contents := contents) (num := 4) (base := 4)
    (hdrAdvance_sane b1) (by decide) (by decide)
  simp only at head
  generalize getbitsBaseM contents h 5 257 = g1 at head a1 a2 a3 b1 b2 b3 c1 c2 c3
  generalize getbitsBaseM contents g1.2 5 1 = g2 at head b1 b2 b3 c1 c2 c3
  generalize getbitsBaseM contents g2.2 4 4 = g3 at head c1 c2 c3
  obtain ⟨d1, d2, d3⟩ := codeLengths_facts contents (List.range g3.1.toNat) g3.2
    (List.replicate 320 0) (hdrAdvance_sane c1) (small_replicate 320)
  generalize List.foldl (codeLengthStepM contents) (g3.2, List.replicate 320 0)
    (List.range g3.1.toNat) = F at head d1 d2 d3
  have adv : HdrAdvance h F.1 := hdrAdvance_trans (hdrAdvance_trans (hdrAdvance_trans a1 b1) c1) d1
  have dest : F.1.dest = h.dest := by rw [d2, c2, b2, a2]
  have adv3 : HdrAdvance h g3.2 := hdrAdvance_trans (hdrAdvance_trans a1 b1) c1
  have dest3 : g3.2.dest = h.dest := by rw [c2, b2, a2]
  split at head
  · simp only [Option.some.injEq] at head
    subst head
    exact ⟨adv3, dest3, rfl, ltSized⟩
  · rcases hb : buildTreeM lt (List.take 19 F.2) 19 with _ | ⟨res, lt1⟩
    · rw [hb] at head; simp at head
    · rw [hb] at head
      obtain ⟨e1, e2, e3⟩ := buildTreeM_facts ltSized (by decide) (by decide)
        (fun i _ => (lenAt_small (small_take d3 19) i).2) hb
      simp only at head
      split at head
      · simp only [Option.some.injEq] at head
        subst head
        rcases e1 with e1 | e1
        · contradiction
        · exact ⟨adv, dest, e1, e2⟩
      · rename_i ok
        have ok : res = TINF_OK := by simpa using ok
        split at head
        · simp only [Option.some.injEq] at head
          subst head
          exact ⟨adv, dest, rfl, e2⟩
        · rename_i nm
          simp only [Option.some.injEq] at head
          subst head
          obtain ⟨f1, f2, _⟩ := e3 ok
          have g1lo := (a3 (by decide) (by decide)).1
          have g1hi := (a3 (by decide) (by decide)).2
          have g2lo := (b3 (by decide) (by decide)).1
          have g2hi := (b3 (by decide) (by decide)).2
          simp at g1hi g2hi
          rw [rel_eq32, norm_eq32, norm_eq32] at nm
          simp at nm
          unfold Huff.maxSymValue sint32 at f1 f2
          rw [norm_eq32] at f1 f2
          refine ⟨adv, dest, g1lo, g1hi, g2lo, g2hi, d3, e2, ?_, ?_⟩ <;> rw [norm_eq32] <;> omega

theorem loop_facts (contents : List Int) (lt : Huff) (total : Int)
    (m0 : 0 ≤ BV.norm 32 lt.maxSym) (m1 : BV.norm 32 lt.maxSym ≤ 18) :
    ∀ (fuel : Nat) (num : Int) (h : Hdr) (lengths : List Int) (e : LengthsEnd), HdrSane h →
      Small lengths → lengthsLoopM contents lt total fuel num h lengths = some e →
      match e with
      | .error res h' => res = TINF_DATA_ERROR ∧ HdrAdvance h h' ∧ h'.dest = h.dest
      | .done h' lengths' => HdrAdvance h h' ∧ h'.dest = h.dest ∧ Small lengths'
  | 0, _, _, _, _, _, _, hl => by simp [lengthsLoopM] at hl
  | fuel + 1, num, h, lengths, e, sane, small, hl => by
      simp only [lengthsLoopM] at hl
      split at hl
      · rcases hd : decodeSymM contents h lt with _ | ⟨sym, h1⟩
        · rw [hd] at hl; simp at hl
        · rw [hd] at hl
          obtain ⟨a1, a2, a3, a4⟩ := decodeSymM_advance sane hd
          simp only at hl
          split at hl
          · simp only [Option.some.injEq] at hl
            subst hl
            exact ⟨rfl, a1, a2⟩
          · rename_i nslt
            rw [rel_slt32 _ _ ⟨m0, by omega⟩ ⟨a3, by omega⟩] at nslt
            simp at nslt
            have s1 := hdrAdvance_sane a1
            obtain ⟨g2a, g2d, _⟩ := getbitsBaseM_advance (contents := contents) (num := 2) (base := 3)
              s1 (by decide) (by decide)
            obtain ⟨g3a, g3d, _⟩ := getbitsBaseM_advance (contents := contents) (num := 3) (base := 3)
              s1 (by decide) (by decide)
            obtain ⟨g7a, g7d, _⟩ := getbitsBaseM_advance (contents := contents) (num := 7) (base := 11)
              s1 (by decide) (by decide)
            split at hl
            · rename_i res h2 heq
              have key : res = TINF_DATA_ERROR ∧ h2 = h1 := by
                repeat' split at heq
                all_goals simp only [Sum.inl.injEq, reduceCtorEq, Prod.mk.injEq] at heq
                exact ⟨heq.1.symm, heq.2.symm⟩
              obtain ⟨rfl, rfl⟩ := key
              simp only [Option.some.injEq] at hl
              subst hl
              exact ⟨rfl, a1, a2⟩
            · rename_i value length h2 heq
              have key : 0 ≤ value ∧ value ≤ 15 ∧ HdrAdvance h1 h2 ∧ h2.dest = h1.dest := by
                repeat' split at heq
                all_goals simp only [Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at heq
                all_goals obtain ⟨rfl, rfl, rfl⟩ := heq
                · exact ⟨(lenAt_small small _).1, (lenAt_small small _).2, g2a, g2d⟩
                · exact ⟨by decide, by decide, g3a, g3d⟩
                · exact ⟨by decide, by decide, g7a, g7d⟩
                · rename_i n16 n17 n18
                  rw [rel_eq32] at n16 n17 n18
                  simp at n16 n17 n18
                  refine ⟨a3, ?_, hdrAdvance_refl s1, rfl⟩
                  omega
              obtain ⟨v0, v1, k1, k2⟩ := key
              have adv := hdrAdvance_trans a1 k1
              have dst : h2.dest = h.dest := k2.trans a2
              split at hl
              · simp only [Option.some.injEq] at hl
                subst hl
                exact ⟨rfl, adv, dst⟩
              · have ih := loop_facts contents lt total m0 m1 fuel _ h2 _ e (hdrAdvance_sane adv)
                  (repeatLengthsM_small small num length value v0 v1) hl
                split at ih
                · obtain ⟨i1, i2, i3⟩ := ih
                  exact ⟨i1, hdrAdvance_trans adv i2, i3.trans dst⟩
                · obtain ⟨i1, i2, i3⟩ := ih
                  exact ⟨hdrAdvance_trans adv i1, i2.trans dst, i3⟩
      · simp only [Option.some.injEq] at hl
        subst hl
        exact ⟨hdrAdvance_refl sane, rfl, small⟩

theorem decodeTreesM_facts {contents : List Int} {h h' : Hdr} {lt dt lt' dt' : Huff} {result : Int}
    (sane : HdrSane h) (ltSized : lt.WellSized) (dtSized : dt.WellSized)
    (decoded : decodeTreesM contents h lt dt = some (result, h', lt', dt')) :
    HdrAdvance h h' ∧ h'.dest = h.dest ∧ (result = TINF_OK ∨ result = TINF_DATA_ERROR) ∧
      lt'.WellSized ∧ dt'.WellSized ∧
      (result = TINF_OK → Decodable lt' ∧
        (BV.relation 32 .eq (BV.norm 32 dt'.maxSym) (BV.norm 32 (-1)) = false → Decodable dt')) :=
by
  have okne : TINF_OK ≠ TINF_DATA_ERROR := by decide
  unfold decodeTreesM at decoded
  rcases hhead : decodeTreesHeadM contents h lt with _ | r
  · rw [hhead] at decoded; simp at decoded
  · rw [hhead] at decoded
    have hf := head_facts sane ltSized hhead
    rcases r with ⟨res, h1, lt1⟩ | ⟨h1, hlit, hdist, lengths, lt1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
      obtain ⟨f1, f2, f3, f4⟩ := hf
      exact ⟨f1, f2, Or.inr f3, f4, dtSized, fun ok => absurd (ok.symm.trans f3) okne⟩
    · obtain ⟨f1, f2, hl0, hl1, hd0, hd1, f3, f4, f5, f6⟩ := hf
      simp only at decoded
      rcases hloop : lengthsLoopM contents lt1 (BV.binaryTotal 32 .add hlit hdist) 320 0 h1 lengths
        with _ | e
      · rw [hloop] at decoded; simp at decoded
      · rw [hloop] at decoded
        have lf := loop_facts contents lt1 _ f5 f6 320 0 h1 lengths e (hdrAdvance_sane f1) f3 hloop
        rcases e with ⟨res, h2⟩ | ⟨h2, lengths2⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
          obtain ⟨l1, l2, l3⟩ := lf
          exact ⟨hdrAdvance_trans f1 l2, l3.trans f2, Or.inr l1, f4, dtSized,
            fun ok => absurd (ok.symm.trans l1) okne⟩
        · obtain ⟨l1, l2, l3⟩ := lf
          have adv := hdrAdvance_trans f1 l1
          have dst := l2.trans f2
          simp only at decoded
          unfold decodeTreesTailM at decoded
          split at decoded
          · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
            exact ⟨adv, dst, Or.inr rfl, f4, dtSized, fun ok => absurd ok (by decide)⟩
          · rename_i n256
            rcases hb : buildTreeM lt1 (List.take hlit.toNat lengths2) hlit with _ | ⟨res1, lt2⟩
            · rw [hb] at decoded; simp at decoded
            · rw [hb] at decoded
              obtain ⟨b1, b2, b3⟩ := buildTreeM_facts f4 (by omega) (by omega)
                (fun i _ => (lenAt_small (small_take l3 _) i).2) hb
              simp only at decoded
              split at decoded
              · rename_i nok
                simp only [Option.some.injEq, Prod.mk.injEq] at decoded
                obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
                exact ⟨adv, dst, b1, b2, dtSized, fun ok => absurd ok nok⟩
              · rename_i ok1
                have ok1 : res1 = TINF_OK := by simpa using ok1
                subst ok1
                have ltDec : Decodable lt2 := by
                  apply (b3 rfl).2.2
                  apply buildTreeM_maxSym (by omega) (by omega) hb
                  refine ⟨256, by omega, ?_⟩
                  have e : lenAt (List.take hlit.toNat lengths2) 256 = lenAt lengths2 256 := by
                    unfold lenAt
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
                    rw [if_pos (by omega)]
                  rw [e]
                  intro z
                  rw [z] at n256
                  exact n256 rfl
                rcases hd : buildTreeM dt (List.take hdist.toNat (List.drop hlit.toNat lengths2)) hdist
                  with _ | ⟨res2, dt2⟩
                · rw [hd] at decoded; simp at decoded
                · rw [hd] at decoded
                  obtain ⟨c1, c2, c3⟩ := buildTreeM_facts dtSized (by omega) (by omega)
                    (fun i _ => (lenAt_small (small_take (small_drop l3 _) _) i).2) hd
                  simp only [Option.some.injEq, Prod.mk.injEq] at decoded
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
                  exact ⟨adv, dst, c1, b2, c2, fun ok => ⟨ltDec, (c3 ok).2.2⟩⟩

end Facts_DecodeTreesM_
export Facts_DecodeTreesM_ (decodeTreesM_facts)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_FixedTrees_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- `Decodable` reads only the counts. -/
theorem decodable_of_counts {t t' : Huff} (h : t.counts = t'.counts)
    (ht : Decodable t) : Decodable t' := by
  have hc : t.count = t'.count := by funext l; simp [Huff.count, h]
  have hk : ∀ l, kraftLeft t l = kraftLeft t' l := by
    intro l; induction l with
    | zero => rfl
    | succ l ih => simp [kraftLeft, ih, hc]
  unfold Decodable at *
  simpa [hk, hc] using ht

theorem fixedTrees_ok :
    Decodable fixedLtree ∧ fixedLtree.WellSized ∧
      ∀ old : Huff, old.WellSized → Decodable (fixedDtree old) ∧ (fixedDtree old).WellSized := by
  refine ⟨?_, ?_, fun old hold => ⟨?_, ?_⟩⟩
  · unfold Decodable; decide
  · unfold Huff.WellSized fixedLtree; simp
  · exact decodable_of_counts (t := fixedDtree ⟨[], [], 0⟩) rfl (by unfold Decodable; decide)
  · obtain ⟨_, h2⟩ := hold
    unfold Huff.WellSized fixedDtree; simp [h2]

end Facts_FixedTrees_
export Facts_FixedTrees_ (fixedTrees_ok)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_UncompressedMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem binaryTotal_nonneg' (width : Nat) (op : BvBinOp) (left right : Int) :
    0 ≤ BV.binaryTotal width op left right := by
  exact TinfP.binaryTotal_nonneg _ _ _ _

theorem readLe16M_nonneg (contents : List Int) (p : Int) : 0 ≤ readLe16M contents p :=
  binaryTotal_nonneg' _ _ _ _

theorem putHdr_facts {d : Int} {contents c : List Int} {h' : Hdr} (nonneg : 0 ≤ d)
    (fits : d + hdrCells ≤ contents.length) (len : c.length = contents.length)
    (adv : HdrAdvance (hdrOf contents d) h')
    (frame : ∀ address : Int, 0 ≤ address →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < h'.dest) →
      cell c address = cell contents address) :
    Advance d contents (putHdr c d h') ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr c d h') d).dest) →
        cell (putHdr c d h') address = cell contents address) := by
  have cl : h'.cells.length = 8 := rfl
  have hc : hdrCells = 8 := rfl
  have fitsC : d.toNat + h'.cells.length ≤ c.length := by rw [cl]; omega
  have hh : hdrOf (putHdr c d h') d = h' := Support.hdrOf_putHdr nonneg (by omega)
  have outer : ∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < h'.dest) →
      cell (putHdr c d h') address = cell contents address := by
    intro address an notHdr notDest
    unfold putHdr
    rw [Support.cell_writeBlock_outside nonneg fitsC an (by rw [cl]; omega)]
    exact frame address an notDest
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold putHdr; rw [Support.writeBlock_length nonneg fitsC, len]
  · rw [hh]; exact adv
  · intro address an below notDest
    rw [hh] at notDest
    exact outer address an (by omega) notDest
  · intro address an notHdr notDest
    rw [hh] at notDest
    exact outer address an notHdr notDest

theorem uncompressedM_advance {d : Int} {contents : List Int} (nonneg : 0 ≤ d)
    (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart)) :
    Advance d contents (uncompressedM contents d).2 ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (uncompressedM contents d).2 d).dest) →
        cell (uncompressedM contents d).2 address = cell contents address) ∧
      ((uncompressedM contents d).1 = TINF_OK ∨ (uncompressedM contents d).1 = TINF_DATA_ERROR ∨
        (uncompressedM contents d).1 = TINF_BUF_ERROR) := by
  have fits8 : d + hdrCells ≤ contents.length := by
    have : Data.size = 618 := rfl
    have : hdrCells = 8 := rfl
    omega
  obtain ⟨bc0, bc32, srcLe, dsLe, dLe⟩ := sane
  obtain ⟨dsNonneg, _, destFits⟩ := destIn
  have selfAdv : Advance d contents contents :=
    ⟨rfl, ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, ⟨bc0, bc32, srcLe, dsLe, dLe⟩⟩,
      fun _ _ _ _ => rfl⟩
  have selfFrame : ∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf contents d).dest) →
      cell contents address = cell contents address := fun _ _ _ _ => rfl
  have lenNonneg := readLe16M_nonneg contents ((hdrOf contents d).source)
  unfold uncompressedM
  simp only []
  split
  · exact ⟨selfAdv, selfFrame, Or.inr (Or.inl rfl)⟩
  split
  · exact ⟨selfAdv, selfFrame, Or.inr (Or.inl rfl)⟩
  split
  · rename_i c1 _ _
    refine ⟨(putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).1,
      (putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).2, Or.inr (Or.inl rfl)⟩ <;>
    exact ⟨rfl, by simp only []; omega, rfl, rfl, Int.le_refl _,
      ⟨bc0, bc32, by simp only []; omega, dsLe, dLe⟩⟩
  split
  · rename_i c1 _ _ _
    refine ⟨(putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).1,
      (putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).2, Or.inr (Or.inr rfl)⟩ <;>
    exact ⟨rfl, by simp only []; omega, rfl, rfl, Int.le_refl _,
      ⟨bc0, bc32, by simp only []; omega, dsLe, dLe⟩⟩
  · rename_i c1 _ c3 c4
    generalize hL : readLe16M contents (hdrOf contents d).source = L at *
    generalize hcells : List.map (BV.norm 8) (slice contents ((hdrOf contents d).source + 4) L)
      = cells
    have cellsLen : cells.length ≤ L.toNat := by
      rw [← hcells]; simp only [List.length_map, slice, List.length_take]; omega
    have destNonneg : 0 ≤ (hdrOf contents d).dest := by omega
    have wfits : (hdrOf contents d).dest.toNat + cells.length ≤ contents.length := by omega
    have adv : HdrAdvance (hdrOf contents d)
        { source := (hdrOf contents d).source + 4 + L,
          sourceEnd := (hdrOf contents d).sourceEnd, tag := 0, bitcount := 0,
          overflow := (hdrOf contents d).overflow, destStart := (hdrOf contents d).destStart,
          dest := (hdrOf contents d).dest + L, destEnd := (hdrOf contents d).destEnd } :=
      ⟨rfl, by simp only []; omega, rfl, rfl, by simp only []; omega,
        ⟨by simp only []; omega, by simp only []; omega, by simp only []; omega,
          by simp only []; omega, by simp only []; omega⟩⟩
    have frame : ∀ address : Int, 0 ≤ address →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf contents d).dest + L) →
        cell (writeBlock contents (hdrOf contents d).dest cells) address = cell contents address := by
      intro address an notDest
      exact Support.cell_writeBlock_outside destNonneg wfits an (by omega)
    have both := putHdr_facts nonneg fits8 (Support.writeBlock_length destNonneg wfits) adv frame
    exact ⟨both.1, both.2, Or.inl rfl⟩

end Facts_UncompressedMAdvance_
export Facts_UncompressedMAdvance_ (uncompressedM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlockOfMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

open LHL.Task.TinfP.Support

theorem tree_cells_length {tree : Huff} (sized : tree.WellSized) :
    tree.cells.length = 305 := by
  obtain ⟨h1, h2⟩ := sized
  simp [Huff.cells, h1, h2]

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem advance_of_frame {d : Int} {c c' : List Int} (sane : HdrSane (hdrOf c d))
    (len : c'.length = c.length) (hdr : hdrOf c' d = hdrOf c d)
    (below : ∀ a : Int, 0 ≤ a → a < d → cell c' a = cell c a) : Advance d c c' := by
  refine ⟨len, ?_, fun a ha hb _ => below a ha hb⟩
  rw [hdr]; exact hdrAdvance_refl sane

theorem putTree_frame {c : List Int} {t d : Int} {tree : Huff} (nonneg : 0 ≤ d)
    (above : d + hdrCells ≤ t) (fits : t + Tree.size ≤ c.length) (sized : tree.WellSized) :
    (putTree c t tree).length = c.length ∧ hdrOf (putTree c t tree) d = hdrOf c d ∧
      ∀ a : Int, 0 ≤ a → a < t → cell (putTree c t tree) a = cell c a := by
  have hl := tree_cells_length sized
  have hc : hdrCells = 8 := rfl
  have hs : Tree.size = 305 := rfl
  have tnn : 0 ≤ t := by omega
  have fitsN : t.toNat + tree.cells.length ≤ c.length := by omega
  refine ⟨writeBlock_length tnn fitsN, ?_, ?_⟩
  · unfold hdrOf putTree
    congr 1
    exact slice_writeBlock_apart (start := d) (length := hdrCells) tnn fitsN nonneg (by unfold Disjoint; omega)
  · intro a ha hb
    exact cell_writeBlock_outside tnn fitsN ha (Or.inl hb)

theorem advance_of_agree {d : Int} {m middle : List Int} (nonneg : 0 ≤ d)
    (sane : HdrSane (hdrOf m d)) (agree : AgreeBelow middle m (d + Data.size)) :
    Advance d m middle := by
  have hc : hdrCells = 8 := rfl
  have hs : Data.size = 618 := rfl
  obtain ⟨sl, _⟩ := agreeBelow_slice agree nonneg (base := d) (length := hdrCells) (by omega)
  obtain ⟨_, cl⟩ := agreeBelow_slice agree (Int.le_refl 0) (base := 0) (length := 0) (by omega)
  refine advance_of_frame sane agree.1 ?_ ?_
  · unfold hdrOf; rw [sl]
  · intro a ha hb; exact cl a ha (by omega)

theorem blockOfM_advance {d btype result : Int} {contents final : List Int} (nonneg : 0 ≤ d)
    (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart))
    (run : BlockOfM d btype contents result final) :
    Advance d contents final ∧
      (result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) := by
  have hc : hdrCells = 8 := rfl
  have hs : Data.size = 618 := rfl
  have hts : Tree.size = 305 := rfl
  have hlt : Data.ltree = 8 := rfl
  have hdt : Data.dtree = 313 := rfl
  have oldLt : (treeOf contents (d + Data.ltree)).WellSized :=
    (putTree_treeOf (by omega) (by omega)).2
  have oldDt : (treeOf contents (d + Data.dtree)).WellSized :=
    (putTree_treeOf (by omega) (by omega)).2
  unfold BlockOfM at run
  by_cases h0 : BV.relation 32 .eq btype 0 = true
  · simp only [h0, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj run
    obtain ⟨a, _, r⟩ := uncompressedM_advance nonneg fits sane destIn
    exact ⟨a, r⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at run
  by_cases h1 : BV.relation 32 .eq btype 1 = true
  · simp only [h1, ↓reduceIte] at run
    obtain ⟨-, fl, fd⟩ := fixedTrees_ok
    obtain ⟨-, fdSized⟩ := fd _ oldDt
    dsimp only [FixedRun] at run
    obtain ⟨l1, h1', b1⟩ := putTree_frame (c := contents) (t := d + Data.ltree) nonneg (by omega)
      (by omega) fl
    obtain ⟨l2, h2', b2⟩ := putTree_frame (c := putTree contents (d + Data.ltree) fixedLtree)
      (t := d + Data.dtree) nonneg (by omega) (by omega) fdSized
    generalize hc' : putTree (putTree contents (d + Data.ltree) fixedLtree) (d + Data.dtree)
      (fixedDtree (treeOf contents (d + Data.dtree))) = c' at run l2 h2' b2
    have hdr : hdrOf c' d = hdrOf contents d := h2'.trans h1'
    have len : c'.length = contents.length := l2.trans l1
    have adv1 : Advance d contents c' := advance_of_frame sane len hdr
      (fun a ha hb => (b2 a ha (by omega)).trans (b1 a ha (by omega)))
    have destIn' : Valid c' (hdrOf c' d).destStart
        ((hdrOf c' d).destEnd - (hdrOf c' d).destStart) := by
      rw [hdr]; obtain ⟨x, y, z⟩ := destIn; exact ⟨x, y, by rw [len]; exact z⟩
    obtain ⟨a, -, r⟩ := blockRun_advance nonneg (by omega) (hdr ▸ sane) destIn' run
    exact ⟨advance_trans adv1 a, r⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at run
  by_cases h2 : BV.relation 32 .eq btype 2 = true
  · simp only [h2, ↓reduceIte] at run
    obtain ⟨code, h, lt, dt, middle, dec, agree, err, ok⟩ := run
    obtain ⟨ha, -, codes, ltS, dtS, -⟩ := decodeTreesM_facts sane oldLt oldDt dec
    have hSane : HdrSane h := ha.2.2.2.2.2
    have pl : (putHdr contents d h).length = contents.length :=
      writeBlock_length nonneg (by simp [Hdr.cells]; omega)
    have ph : hdrOf (putHdr contents d h) d = h := hdrOf_putHdr nonneg (by omega)
    obtain ⟨l1, h1', b1⟩ := putTree_frame (c := putHdr contents d h) (t := d + Data.ltree) nonneg
      (by omega) (by omega) ltS
    obtain ⟨l2, h2', b2⟩ := putTree_frame (c := putTree (putHdr contents d h) (d + Data.ltree) lt)
      (t := d + Data.dtree) nonneg (by omega) (by omega) dtS
    generalize hm : putTree (putTree (putHdr contents d h) (d + Data.ltree) lt) (d + Data.dtree) dt
      = m at agree l2 h2' b2
    have hdrM : hdrOf m d = h := h2'.trans (h1'.trans ph)
    have lenM : m.length = contents.length := l2.trans (l1.trans pl)
    have advM : Advance d contents m := by
      refine ⟨lenM, hdrM ▸ ha, fun a an ab _ => ?_⟩
      rw [b2 a an (by omega), b1 a an (by omega)]
      exact cell_writeBlock_outside nonneg (by simp [Hdr.cells]; omega) an (Or.inl ab)
    have advMid : Advance d contents middle :=
      advance_trans advM (advance_of_agree nonneg (hdrM ▸ hSane) agree)
    by_cases hcode : code = TINF_OK
    · have br := ok hcode
      have lenMid : middle.length = contents.length := agree.1.trans lenM
      have hdrMid : hdrOf middle d = h := by
        obtain ⟨sl, _⟩ := agreeBelow_slice agree nonneg (base := d) (length := hdrCells)
          (by omega)
        unfold hdrOf at hdrM ⊢; rw [sl]; exact hdrM
      have destIn' : Valid middle (hdrOf middle d).destStart
          ((hdrOf middle d).destEnd - (hdrOf middle d).destStart) := by
        rw [hdrMid, ha.2.2.1, ha.2.2.2.1]; obtain ⟨x, y, z⟩ := destIn
        exact ⟨x, y, by rw [lenMid]; exact z⟩
      obtain ⟨a, -, r⟩ := blockRun_advance nonneg (by omega) (hdrMid ▸ hSane) destIn' br
      exact ⟨advance_trans advMid a, r⟩
    · obtain ⟨rfl, rfl⟩ := err hcode
      refine ⟨advMid, ?_⟩
      rcases codes with c | c
      · exact absurd c hcode
      · exact Or.inr (Or.inl c)
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨advance_of_frame sane rfl rfl (fun _ _ _ => rfl), Or.inr (Or.inl rfl)⟩

end Facts_BlockOfMAdvance_
export Facts_BlockOfMAdvance_ (blockOfM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlocksRunAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem dataSize : Data.size = 618 := by
  simp [Data.size, Data.dtree, Data.ltree, Tree.size]

/-- Reading bits through the header at `d` advances the memory. -/
theorem getbitsAt_advance {d num v : Int} {contents c : List Int} (nonneg : 0 ≤ d)
    (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (low : 0 ≤ num) (high : num ≤ 25) (read : getbitsAt contents d num = (v, c)) :
    Advance d contents c := by
  have ds := dataSize
  have fitsH : d + hdrCells ≤ contents.length := by unfold hdrCells; omega
  have fitsC : d.toNat + (getbitsM contents (hdrOf contents d) num).2.cells.length ≤
      contents.length := by simp [Hdr.cells]; omega
  unfold getbitsAt at read
  simp only [Prod.mk.injEq] at read
  obtain ⟨_, rfl⟩ := read
  obtain ⟨adv, dest, _, _⟩ := getbitsM_advance (num := num) (contents := contents) sane low high
  refine ⟨Support.writeBlock_length nonneg fitsC, ?_, ?_⟩
  · rw [Support.hdrOf_putHdr nonneg fitsH]; exact adv
  · intro address nonneg' below _
    exact Support.cell_writeBlock_outside nonneg fitsC nonneg' (Or.inl below)

/-- The hypotheses carried along an advance. -/
theorem carry {d : Int} {contents c : List Int} (adv : Advance d contents c)
    (fits : d + Data.size ≤ contents.length)
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart)) :
    d + Data.size ≤ c.length ∧ HdrSane (hdrOf c d) ∧
      Valid c (hdrOf c d).destStart ((hdrOf c d).destEnd - (hdrOf c d).destStart) := by
  obtain ⟨len, ⟨_, _, ds, de, _, sane'⟩, _⟩ := adv
  obtain ⟨v1, v2, v3⟩ := destIn
  exact ⟨by omega, sane', by omega, by omega, by rw [ds, de, len]; exact v3⟩

theorem blocksRun_advance {d result : Int} {contents final : List Int} (nonneg : 0 ≤ d)
    (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart))
    (run : BlocksRun d contents result final) :
    Advance d contents final ∧
      (result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) := by
  induction run with
  | stop r1 r2 block codes =>
      have a1 := getbitsAt_advance nonneg fits sane (by decide) (by decide) r1
      obtain ⟨f1, s1, v1⟩ := carry a1 fits destIn
      have a2 := getbitsAt_advance nonneg f1 s1 (by decide) (by decide) r2
      obtain ⟨f2, s2, v2⟩ := carry a2 f1 v1
      obtain ⟨a3, c3⟩ := blockOfM_advance nonneg f2 s2 v2 block
      exact ⟨Support.advance_trans (Support.advance_trans a1 a2) a3, c3⟩
  | last r1 r2 block _ =>
      have a1 := getbitsAt_advance nonneg fits sane (by decide) (by decide) r1
      obtain ⟨f1, s1, v1⟩ := carry a1 fits destIn
      have a2 := getbitsAt_advance nonneg f1 s1 (by decide) (by decide) r2
      obtain ⟨f2, s2, v2⟩ := carry a2 f1 v1
      obtain ⟨a3, _⟩ := blockOfM_advance nonneg f2 s2 v2 block
      exact ⟨Support.advance_trans (Support.advance_trans a1 a2) a3, Or.inl rfl⟩
  | more r1 r2 block _ _ ih =>
      have a1 := getbitsAt_advance nonneg fits sane (by decide) (by decide) r1
      obtain ⟨f1, s1, v1⟩ := carry a1 fits destIn
      have a2 := getbitsAt_advance nonneg f1 s1 (by decide) (by decide) r2
      obtain ⟨f2, s2, v2⟩ := carry a2 f1 v1
      obtain ⟨a3, _⟩ := blockOfM_advance nonneg f2 s2 v2 block
      obtain ⟨f3, s3, v3⟩ := carry a3 f2 v2
      obtain ⟨a4, codes⟩ := ih f3 s3 v3
      exact ⟨Support.advance_trans (Support.advance_trans (Support.advance_trans a1 a2) a3) a4,
        codes⟩

end Facts_BlocksRunAdvance_
export Facts_BlocksRunAdvance_ (blocksRun_advance)
end TinfP.Facts
namespace TinfP.Meaning
namespace Meaning_GetbitsMReader_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_nat {w n : Nat} (h : n < 2 ^ w) : BV.norm w (n : Int) = n := by
  bv_omega

theorem or_shl (t byte c : Nat) (ht : t < 2^c) (hb : byte < 256) (hc : c ≤ 24) :
    BV.binaryTotal 32 .or (BV.norm 32 t) (BV.binaryTotal 32 .shl (BV.norm 8 byte) (BV.norm 32 c)) = ((t + byte*2^c : Nat) : Int) := by
  have p : 2 ^ c ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hc
  have hbc : byte * 2 ^ c < 2 ^ 32 := by
    calc byte * 2 ^ c < 256 * 2 ^ 24 := by
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos c)) (Nat.mul_le_mul_left _ p)
      _ = 2 ^ 32 := rfl
  have hsum : t + byte * 2 ^ c < 2 ^ 32 := by
    calc t + byte * 2 ^ c < 2 ^ c + byte * 2 ^ c := by omega
      _ = (byte + 1) * 2 ^ c := by rw [Nat.succ_mul]; omega
      _ ≤ 256 * 2 ^ 24 := Nat.mul_le_mul (by omega) p
      _ = 2 ^ 32 := rfl
  rw [norm_nat (w := 32) (by omega), norm_nat (w := 8) (by omega), norm_nat (w := 32) (by omega)]
  have hs : BV.binaryTotal 32 .shl (byte : Int) (c : Int) = (byte : Int) * 2 ^ c := by
    rw [TinfP.bv_shl, Int.emod_eq_of_lt (Int.natCast_nonneg c) (by simp only [Int.reducePow]; omega),
      Int.toNat_natCast]
    exact Int.emod_eq_of_lt (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (LHL.Lib.two_pow_pos c)))
      (by exact_mod_cast hbc)
  rw [hs, TinfP.bv_or_disjoint' (Int.natCast_nonneg _) (by exact_mod_cast ht) (Int.natCast_nonneg _)
    (by exact_mod_cast (show byte * 2 ^ c + t < 2 ^ 32 by omega))] <;> try rfl
  push_cast; exact Int.add_comm _ _

theorem mask_bits (T n : Nat) (hT : T < 2 ^ 32) (hn : n ≤ 25) :
    BV.norm 32 (BV.binaryTotal 64 .and (BV.norm 32 (T : Int))
      (BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 (n : Int)) 1)) = ((T % 2 ^ n : Nat) : Int) := by
  have mask : ∀ m : Nat, m < 26 →
      BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 (m : Int)) 1 = (2 : Int) ^ m - 1 := by
    decide
  rw [mask n (by omega), norm_nat (w := 32) hT]
  have hand : BV.binaryTotal 64 .and (T : Int) (2 ^ n - 1) = (T : Int) % 2 ^ n := by
    unfold BV.binaryTotal; rw [LHL.Lib.bvBinop_and_mask (by omega)]
  rw [hand]
  have : ((T % 2 ^ n : Nat) : Int) = (T : Int) % 2 ^ n := by push_cast; rfl
  rw [← this]; exact norm_nat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hT)

theorem lshr_bits (T n : Nat) (hT : T < 2 ^ 32) (hn : n ≤ 25) :
    BV.binaryTotal 32 .lshr (BV.norm 32 (T : Int)) (n : Int) = ((T / 2 ^ n : Nat) : Int) := by
  rw [norm_nat (w := 32) hT, TinfP.bv_lshr, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hT),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by simp only [Int.reducePow]; omega), Int.toNat_natCast]
  push_cast; rfl

theorem sub_bits (c n : Nat) (hc : c ≤ 32) (hn : n ≤ c) :
    BV.binaryTotal 32 .sub (BV.norm 32 (c : Int)) (n : Int) = ((c - n : Nat) : Int) := by
  bv_omega

theorem vbit_lt (src : List Int) (i : Nat) : vbit src i < 2 := by
  unfold vbit; split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem vbitsVal_add (src : List Int) (p a : Nat) :
    ∀ b, vbitsVal src p (a + b) = vbitsVal src p a + 2 ^ a * vbitsVal src (p + a) b
  | 0 => by simp [vbitsVal]
  | b + 1 => by
      have ih := vbitsVal_add src p a b
      unfold vbitsVal at ih ⊢
      rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_append,
        List.sum_append, List.sum_append, ih]
      simp [Nat.pow_add, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm]

theorem vbitsVal_lt (src : List Int) (p : Nat) : ∀ n, vbitsVal src p n < 2 ^ n
  | 0 => by simp [vbitsVal]
  | n + 1 => by
      have h := vbitsVal_add src p n 1
      have ih := vbitsVal_lt src p n
      have b : vbitsVal src (p + n) 1 < 2 := by
        simp [vbitsVal]; exact vbit_lt src (p + n)
      rw [h, Nat.pow_succ]
      have : 2 ^ n * vbitsVal src (p + n) 1 ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ (by omega)
      omega

theorem vbitsVal_mod (src : List Int) (p n c : Nat) (h : n ≤ c) :
    vbitsVal src p c % 2 ^ n = vbitsVal src p n ∧
      vbitsVal src p c / 2 ^ n = vbitsVal src (p + n) (c - n) := by
  have e := vbitsVal_add src p n (c - n)
  rw [Nat.add_sub_cancel' h] at e
  have lt := vbitsVal_lt src p n
  have pos : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [e]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  · rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, Nat.zero_add]

theorem bits_sum (x : Nat) : ∀ n,
    ((List.range n).map fun i => x / 2 ^ i % 2 * 2 ^ i).sum = x % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, bits_sum x n, Nat.mod_pow_succ]
      simp [Nat.mul_comm]

theorem vbitsVal_byte (src : List Int) (k : Nat) (bytes : ByteString src) :
    vbitsVal src (8 * k) 8 = if k < src.length then (src.getD k 0).toNat else 0 := by
  split
  next lt =>
    have b := bytes (src.getD k 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; exact List.getElem_mem lt)
    have e : ∀ i ∈ List.range 8, vbit src (8 * k + i) * 2 ^ i = (src.getD k 0).toNat / 2 ^ i % 2 * 2 ^ i := by
      intro i hi
      have hi' := List.mem_range.mp hi
      unfold vbit
      rw [if_pos (by omega)]
      have d : (8 * k + i) / 8 = k := by omega
      have m : (8 * k + i) % 8 = i := by omega
      rw [d, m]
    unfold vbitsVal
    rw [List.map_congr_left e, bits_sum]
    apply Nat.mod_eq_of_lt
    have := b.2; have := b.1
    show _ < 256
    omega
  next ge =>
    unfold vbitsVal
    have e : ∀ i ∈ List.range 8, vbit src (8 * k + i) * 2 ^ i = 0 := by
      intro i hi
      unfold vbit
      rw [if_neg (by omega)]; simp
    rw [List.map_congr_left e]
    rfl

theorem cell_of_slice {contents src : List Int} {base : Int} {k : Nat}
    (source : slice contents base src.length = src) (nonneg : 0 ≤ base) (lt : k < src.length) :
    cell contents (base + k) = src.getD k 0 := by
  have hk : (base + (k : Int)).toNat = base.toNat + k := by omega
  unfold cell
  conv => rhs; rw [← source]
  unfold slice
  rw [hk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    if_pos (by omega), List.getElem?_drop]

theorem add8 {b : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) :
    BV.binaryTotal 32 .add (BV.norm 32 b) 8 = b + 8 := by
  bv_omega

theorem slt_iff {b n : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) (n0 : 0 ≤ n) (n1 : n ≤ 25) :
    BV.relation 32 .slt (BV.norm 32 b) n = decide (b < n) := by
  bv_omega

/-- The reader during the refill: `bitcount ≤ 32` bits held past `pos`. -/
def Held (srcBase : Int) (src : List Int) (h : Hdr) (pos : Nat) : Prop :=
  h.sourceEnd = srcBase + src.length ∧ 0 ≤ h.bitcount ∧ h.bitcount ≤ 32 ∧
    (pos + h.bitcount.toNat) % 8 = 0 ∧
    h.source = srcBase + min ((pos + h.bitcount.toNat) / 8) src.length ∧
    h.overflow = (if src.length < (pos + h.bitcount.toNat) / 8 then 1 else 0) ∧
    h.tag = vbitsVal src pos h.bitcount.toNat

theorem refillStepM_held {srcBase : Int} {src contents : List Int} {h : Hdr} {pos : Nat}
    (held : Held srcBase src h pos) (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (b24 : h.bitcount ≤ 24) :
    Held srcBase src (refillStepM contents h) pos ∧
      (refillStepM contents h).bitcount = h.bitcount + 8 ∧
      (refillStepM contents h).destStart = h.destStart ∧
      (refillStepM contents h).dest = h.dest ∧ (refillStepM contents h).destEnd = h.destEnd := by
  obtain ⟨hend, b0, _, hmod, hsrc, hov, htag⟩ := held
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le b0
  have ctn : h.bitcount.toNat = c := by omega
  rw [ctn] at hmod hsrc hov htag
  obtain ⟨k, hk⟩ : ∃ k, pos + c = 8 * k := ⟨(pos + c) / 8, by omega⟩
  have kdiv : (pos + c) / 8 = k := by omega
  rw [kdiv] at hsrc hov
  have hsplit := vbitsVal_add src pos c 8
  rw [hk, vbitsVal_byte src k bytes] at hsplit
  have bits := add8 b0 (by omega)
  have Vlt := vbitsVal_lt src pos c
  have c' : (h.bitcount + 8).toNat = c + 8 := by omega
  have k' : (pos + (c + 8)) / 8 = k + 1 := by omega
  have m' : (pos + (c + 8)) % 8 = 0 := by omega
  unfold refillStepM
  split
  next ne =>
    have klt : k < src.length := by
      apply Nat.lt_of_not_le; intro hle; apply ne; rw [hsrc, hend, Nat.min_eq_right hle]
    rw [if_pos klt] at hsplit
    have b := bytes (src.getD k 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem klt]; exact List.getElem_mem klt)
    have hcell : cell contents h.source = (((src.getD k 0).toNat : Nat) : Int) := by
      rw [hsrc, Nat.min_eq_left (by omega), cell_of_slice source srcNonneg klt]; omega
    refine ⟨⟨hend, by simp only []; omega, by simp only []; omega, ?_, ?_, ?_, ?_⟩,
      bits, rfl, rfl, rfl⟩
    · simp only []; rw [bits, c']; exact m'
    · simp only []; rw [bits, c', k', hsrc, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      omega
    · simp only [bits, c', k', hov]; rw [if_neg (by omega), if_neg (by omega)]
    · simp only []
      rw [bits, c', htag, hcell, hc, or_shl _ _ _ Vlt (by omega) (by omega), hsplit, Nat.mul_comm]
  next eq =>
    have kge : src.length ≤ k := by
      apply Nat.le_of_not_lt; intro hlt; apply eq
      rw [hsrc, hend, Nat.min_eq_left (by omega)]; omega
    rw [if_neg (by omega)] at hsplit
    refine ⟨⟨hend, by simp only []; omega, by simp only []; omega, ?_, ?_, ?_, ?_⟩,
      bits, rfl, rfl, rfl⟩
    · simp only []; rw [bits, c']; exact m'
    · simp only []; rw [bits, c', k', hsrc, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    · simp only [bits, c', k']; rw [if_pos (by omega)]
    · simp only []; rw [bits, c', htag, hsplit]; simp

theorem refillLoopM_held {srcBase : Int} {src contents : List Int} {pos : Nat} {num : Int}
    (bytes : ByteString src) (source : slice contents srcBase src.length = src)
    (srcNonneg : 0 ≤ srcBase) (low : 0 ≤ num) (high : num ≤ 25) :
    ∀ (fuel : Nat) (h : Hdr), Held srcBase src h pos → h.bitcount ≤ num + 7 →
      num ≤ h.bitcount + 8 * fuel →
      Held srcBase src (refillLoopM contents num fuel h) pos ∧
        num ≤ (refillLoopM contents num fuel h).bitcount ∧
        (refillLoopM contents num fuel h).bitcount ≤ num + 7 ∧
        (refillLoopM contents num fuel h).destStart = h.destStart ∧
        (refillLoopM contents num fuel h).dest = h.dest ∧
        (refillLoopM contents num fuel h).destEnd = h.destEnd
  | 0, h, held, b7, enough => ⟨held, show num ≤ h.bitcount by omega, b7, rfl, rfl, rfl⟩
  | fuel + 1, h, held, b7, enough => by
      rw [refillLoopM, slt_iff held.2.1 held.2.2.1 low high]
      by_cases lt : h.bitcount < num
      · rw [if_pos (by simpa using lt)]
        obtain ⟨held', bc, d1, d2, d3⟩ :=
          refillStepM_held held bytes source srcNonneg (by omega)
        obtain ⟨held'', n1, n2, e1, e2, e3⟩ :=
          refillLoopM_held bytes source srcNonneg low high fuel (refillStepM contents h) held'
            (by omega) (by omega)
        exact ⟨held'', n1, n2, e1.trans d1, e2.trans d2, e3.trans d3⟩
      · rw [if_neg (by simpa using lt)]
        exact ⟨held, by omega, b7, rfl, rfl, rfl⟩

theorem getbitsM_reader {srcBase : Int} {src contents : List Int} {h : Hdr} {pos : Nat} {num : Int}
    (reader : ReaderAt srcBase src h pos) (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (low : 0 ≤ num) (high : num ≤ 25) :
    (getbitsM contents h num).1 = vbitsVal src pos num.toNat ∧
      ReaderAt srcBase src (getbitsM contents h num).2 (pos + num.toNat) ∧
      (getbitsM contents h num).2.destStart = h.destStart ∧
      (getbitsM contents h num).2.dest = h.dest ∧ (getbitsM contents h num).2.destEnd = h.destEnd := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le low
  have nn : (n : Int).toNat = n := rfl
  rw [nn]
  obtain ⟨hend, b0, b7, hmod, hsrc, hov, htag⟩ := reader
  obtain ⟨held, n1, n2, d1, d2, d3⟩ :=
    refillLoopM_held bytes source srcNonneg low high 5 h
      ⟨hend, b0, by omega, hmod, hsrc, hov, htag⟩ (by omega) (by omega)
  obtain ⟨hend', b0', b32', hmod', hsrc', hov', htag'⟩ := held
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le b0'
  have ctn : (refillLoopM contents (n : Int) 5 h).bitcount.toNat = c := by omega
  rw [ctn] at hmod' hsrc' hov' htag'
  have Vlt := vbitsVal_lt src pos c
  have p : 2 ^ c ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨m1, m2⟩ := vbitsVal_mod src pos n c (by omega)
  unfold getbitsM getbitsNoRefillM refillM
  simp only []
  rw [htag', mask_bits _ _ (by omega) (by omega), lshr_bits _ _ (by omega) (by omega), hc,
    sub_bits _ _ (by omega) (by omega), m1, m2]
  have e : (((c - n : Nat) : Int)).toNat = c - n := rfl
  refine ⟨rfl, ⟨hend', by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_⟩, d1, d2, d3⟩
  · rw [e]; omega
  · rw [e, hsrc', show pos + n + (c - n) = pos + c by omega]
  · rw [e, hov', show pos + n + (c - n) = pos + c by omega]
  · rw [e]

end Meaning_GetbitsMReader_
export Meaning_GetbitsMReader_ (getbitsM_reader)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeSymMReader_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eq' (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem binaryTotal_add' (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_sub' (width : Nat) (left right : Int) :
    BV.binaryTotal width .sub left right = (left - right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_mul' (width : Nat) (left right : Int) :
    BV.binaryTotal width .mul left right = left * right % 2 ^ width := by
  bv_omega

theorem relation_slt32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .slt left right = decide (left < right) := by
  bv_omega

theorem relation_sle32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .sle left right = decide (left ≤ right) := by
  bv_omega

theorem count_nonneg (t : Huff) (l : Nat) : 0 ≤ t.count l := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_nonneg _ (by decide)

theorem count_lt (t : Huff) (l : Nat) : t.count l < 65536 := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_lt_of_pos _ (by decide)

theorem vbit_lt (src : List Int) (i : Nat) : vbit src i < 2 := by
  unfold vbit; split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem vbitsVal_one (src : List Int) (pos : Nat) : vbitsVal src pos 1 = vbit src pos := by
  simp [vbitsVal]

theorem loop_reader {srcBase : Int} {src contents : List Int} {t : Huff} {sym : Int}
    {p : Nat} (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase) :
    ∀ k l : Nat, l + k = 15 → ∀ (base offs : Int) (h : Hdr) (pos : Nat),
      ReaderAt srcBase src h pos → 0 ≤ base → base ≤ l * 65535 → 0 ≤ offs → offs < 2 ^ l →
      tinfDecodeLoop t (vbit src) (k + 1) base offs (l + 1) pos = some (sym, p) →
      ∃ base' offs' h', decodeLoopM contents t (k + 1) base offs (l + 1) h =
        some (base', offs', h') ∧ 0 ≤ base' + offs' ∧ base' + offs' < 288 ∧
        t.symbol (base' + offs').toNat = sym ∧ ReaderAt srcBase src h' p ∧
        h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
  intro k
  induction k with
  | zero =>
      intro l hl base offs h pos _ _ _ _ _ dec
      have : l = 15 := by omega
      subst this
      simp [tinfDecodeLoop] at dec
  | succ k ih =>
      intro l hl base offs h pos reader base0 base1 offs0 offs1 dec
      obtain ⟨bitEq, reader', ds, dd, de⟩ :=
        getbitsM_reader (num := 1) reader bytes source srcNonneg (by decide) (by decide)
      simp only [Int.toNat_one, vbitsVal_one] at bitEq reader'
      have bitLt := vbit_lt src pos
      have powLe : (2 : Int) ^ l ≤ 2 ^ 14 := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show l ≤ 14 by omega)
        exact_mod_cast this
      have powSucc : (2 : Int) ^ (l + 1) = 2 * 2 ^ l := by rw [Int.pow_succ]; omega
      have cnt0 := count_nonneg t (l + 1)
      have cnt1 := count_lt t (l + 1)
      have offsEq : BV.binaryTotal 32 .add (BV.binaryTotal 32 .mul 2 offs)
          (getbitsM contents h 1).1 = 2 * offs + (vbit src pos : Int) := by
        rw [bitEq, binaryTotal_add', binaryTotal_mul', Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)]
      have cEq : BV.norm 16 (t.counts.getD (sint32 ((l + 1 : Nat) : Int)).toNat 0) =
          t.count (l + 1) := by
        have sint : sint32 ((l + 1 : Nat) : Int) = ((l + 1 : Nat) : Int) := by
          unfold sint32; rw [norm_eq', Int.emod_eq_of_lt (by omega) (by omega)]; omega
        rw [sint, Int.toNat_natCast]; rfl
      have lenLe : BV.relation 32 .sle ((l + 1 : Nat) : Int) 15 = true := by
        rw [relation_sle32' _ _ (by omega) (by omega)]; simp; omega
      have notGt : ¬ (15 < l + 1) := by omega
      rw [tinfDecodeLoop, if_neg notGt] at dec
      rw [decodeLoopM]
      push_cast at cEq lenLe
      rw [offsEq, lenLe, if_pos rfl, cEq]
      dsimp only
      rw [relation_slt32' _ _ (by omega) (by omega)]
      by_cases stop : 2 * offs + (vbit src pos : Int) < t.count (l + 1)
      · rw [if_pos (by simpa using stop)]
        rw [if_pos stop] at dec
        by_cases range : 0 ≤ base + (2 * offs + (vbit src pos : Int)) ∧
            base + (2 * offs + (vbit src pos : Int)) < 288
        · rw [if_pos range] at dec
          simp only [Option.some.injEq, Prod.mk.injEq] at dec
          obtain ⟨symEq, pEq⟩ := dec
          subst pEq
          exact ⟨_, _, _, rfl, range.1, range.2, symEq, reader', ds, dd, de⟩
        · rw [if_neg range] at dec; cases dec
      · rw [if_neg (by simpa using stop)]
        rw [if_neg stop] at dec
        have baseEq : BV.binaryTotal 32 .add base (t.count (l + 1)) =
            base + t.count (l + 1) := by
          rw [binaryTotal_add', Int.emod_eq_of_lt (by omega) (by omega)]
        have offsEq' : BV.binaryTotal 32 .sub (2 * offs + (vbit src pos : Int))
            (t.count (l + 1)) = 2 * offs + (vbit src pos : Int) - t.count (l + 1) := by
          rw [binaryTotal_sub', Int.emod_eq_of_lt (by omega) (by omega)]
        have lenEq : BV.binaryTotal 32 .add ((l : Int) + 1) 1 = ((l + 1 + 1 : Nat) : Int) := by
          rw [binaryTotal_add', Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; omega
        rw [baseEq, offsEq', lenEq]
        obtain ⟨b', o', h', run, r0, r1, symEq, rd, ds', dd', de'⟩ :=
          ih (l + 1) (by omega) (base + t.count (l + 1))
            (2 * offs + (vbit src pos : Int) - t.count (l + 1)) _ _ reader' (by omega)
            (by push_cast; omega) (by omega) (by rw [powSucc]; omega) dec
        exact ⟨b', o', h', run, r0, r1, symEq, rd, ds'.trans ds, dd'.trans dd, de'.trans de⟩

theorem decodeSymM_reader {srcBase : Int} {src contents : List Int} {h : Hdr} {pos p : Nat}
    {t : Huff} {sym : Int}
    (reader : ReaderAt srcBase src h pos) (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (decoded : tinfDecode t (vbit src) pos = some (sym, p)) :
    ∃ h', decodeSymM contents h t = some (sym, h') ∧ ReaderAt srcBase src h' p ∧
      h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
  obtain ⟨base, offs, h', run, r0, r1, symEq, rd, ds, dd, de⟩ :=
    loop_reader (t := t) bytes source srcNonneg 15 0 rfl 0 0 h pos reader (Int.le_refl _)
      (by simp) (Int.le_refl _) (by simp) decoded
  have run' : decodeLoopM contents t 16 0 0 1 h = some (base, offs, h') := run
  have index : BV.binaryTotal 32 .add base offs = base + offs := by
    rw [binaryTotal_add', Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨h', ?_, rd, ds, dd, de⟩
  unfold decodeSymM
  rw [run']
  simp only [index, relation_sle32' 0 (base + offs) (by omega) (by omega),
    relation_slt32' (base + offs) 288 (by omega) (by omega)]
  simp only [decide_eq_true (by omega : (0 : Int) ≤ base + offs),
    decide_eq_true (by omega : base + offs < 288), Bool.and_self, if_true]
  have sint : sint32 (base + offs) = base + offs := by
    unfold sint32; rw [norm_eq', Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [sint, ← symEq]; rfl

end Meaning_DecodeSymMReader_
export Meaning_DecodeSymMReader_ (decodeSymM_reader)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_SymbolForCanonical_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem rev_lt (x w : Nat) : ZlibFormat.reverseBits x w < 2 ^ w := by
  induction w generalizing x with
  | zero => simp [ZlibFormat.reverseBits]
  | succ w ih =>
    simp only [ZlibFormat.reverseBits]
    have h1 := ih (x / 2)
    have h2 : x % 2 ≤ 1 := by omega
    have : x % 2 * 2 ^ w ≤ 1 * 2 ^ w := Nat.mul_le_mul_right _ h2
    rw [Nat.pow_succ]; omega

theorem rev_inj {x y w : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : ZlibFormat.reverseBits x w = ZlibFormat.reverseBits y w) : x = y := by
  induction w generalizing x y with
  | zero => simp at hx hy; omega
  | succ w ih =>
    simp only [ZlibFormat.reverseBits] at h
    have ax := rev_lt (x / 2) w
    have ay := rev_lt (y / 2) w
    have hp : 0 < 2 ^ w := Nat.two_pow_pos w
    have hm : x % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one y with h2 | h2 <;> rw [h1, h2] at h <;> omega
    have hr : ZlibFormat.reverseBits (x / 2) w = ZlibFormat.reverseBits (y / 2) w := by
      rw [hm] at h; omega
    rw [Nat.pow_succ] at hx hy
    have := ih (by omega) (by omega) hr
    omega

theorem buildAvail_down (L : List Nat) (n k : Nat) {a : Int}
    (h : buildAvail L (n + k) = some a) : ∃ b, buildAvail L n = some b := by
  induction k generalizing a with
  | zero => exact ⟨a, h⟩
  | succ k ih =>
    rw [← Nat.add_assoc] at h
    simp only [buildAvail] at h
    cases hb : buildAvail L (n + k) with
    | none => simp [hb] at h
    | some b => exact ih hb

theorem buildAvail_eq (L : List Nat) (w : Nat) {a : Int}
    (h : buildAvail L w = some a) : a = 2 ^ w - (ZlibFormat.firstCode L w : Int) := by
  induction w generalizing a with
  | zero => simp [buildAvail] at h; simp [ZlibFormat.firstCode, h]
  | succ w ih =>
    simp only [buildAvail] at h
    cases hb : buildAvail L w with
    | none => simp [hb] at h
    | some b =>
      have hb' := ih hb
      simp only [hb] at h
      rcases w with _ | w
      · simp at h
        simp [ZlibFormat.firstCode] at hb' ⊢
        omega
      · by_cases hlt : b < (countOf L (w + 1) : Int)
        · simp [hlt] at h
        · simp [hlt] at h
          subst h
          simp only [ZlibFormat.firstCode, countOf, ZlibFormat.countLength] at hb' ⊢
          push_cast
          rw [hb', Int.pow_succ]
          simp only [countOf] at hlt
          omega

theorem fc_bound {L : List Nat} {w : Nat} (ok : BuildOk L) (wLow : 1 ≤ w) (wHigh : w ≤ 15) :
    ZlibFormat.firstCode L w + countOf L w ≤ 2 ^ w := by
  obtain ⟨a, ha, -, -⟩ := ok
  obtain ⟨b, hb⟩ := buildAvail_down L (w + 1) (15 - w) (a := a) (by
    rw [show w + 1 + (15 - w) = 16 by omega]; exact ha)
  simp only [buildAvail] at hb
  cases hc : buildAvail L w with
  | none => simp [hc] at hb
  | some c =>
    have := buildAvail_eq L w hc
    simp only [hc, if_neg (show w ≠ 0 by omega)] at hb
    by_cases hlt : c < (countOf L w : Int)
    · simp [hlt] at hb
    · have : ((ZlibFormat.firstCode L w + countOf L w : Nat) : Int) ≤ ((2 ^ w : Nat) : Int) := by
        push_cast; omega
      exact_mod_cast this

abbrev P (L : List Nat) (w : Nat) (i : Nat) : Bool := L.getD i 0 == w

theorem prev_eq (L : List Nat) (w : Nat) :
    ∀ s, s ≤ L.length →
      ZlibFormat.previousOfLength L s w = ((List.range s).filter (P L w)).length := by
  intro s
  induction s with
  | zero => intro _; simp [ZlibFormat.previousOfLength]
  | succ s ih =>
    intro hs
    have ih := ih (by omega)
    simp only [ZlibFormat.previousOfLength] at ih ⊢
    rw [List.take_add_one, List.filter_append, List.length_append, ih, List.range_succ,
      List.filter_append, List.length_append]
    have : L[s]? = some (L.getD s 0) := by
      simp [List.getD, List.getElem?_eq_getElem (show s < L.length by omega)]
    rw [this]
    simp only [Option.toList, List.filter, P]
    cases (L.getD s 0 == w) <;> rfl

theorem count_eq (L : List Nat) (w : Nat) :
    countOf L w = (symsOfLength L w).length := by
  have := prev_eq L w L.length (Nat.le_refl _)
  simp only [ZlibFormat.previousOfLength, List.take_length] at this
  exact this

theorem prev_lt (L : List Nat) (w s : Nat) (hs : P L w s = true) (hl : s < L.length) :
    ((List.range s).filter (P L w)).length < (symsOfLength L w).length := by
  have h1 : ((List.range (s + 1)).filter (P L w)).length = ((List.range s).filter (P L w)).length + 1 := by
    rw [List.range_succ, List.filter_append]; simp [hs]
  have h2 : ((List.range (s + 1)).filter (P L w)).length ≤ (symsOfLength L w).length := by
    unfold symsOfLength
    apply List.IsPrefix.length_le
    apply List.IsPrefix.filter
    obtain ⟨k, hk⟩ : ∃ k, L.length = s + 1 + k := ⟨L.length - (s + 1), by omega⟩
    rw [hk, List.range_add (n := s + 1) (m := k)]; exact List.prefix_append _ _
  omega

theorem find_eq (p : Nat → Bool) (k : Nat) :
    ∀ N, (List.range N).find? (fun s => p s && ((List.range s).filter p).length == k) =
      ((List.range N).filter p)[k]? := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.find?_append, List.filter_append, ih, List.getElem?_append]
    split
    · rename_i hk
      rw [List.getElem?_eq_getElem hk]; simp
    · rename_i hk
      rw [List.getElem?_eq_none (by omega)]
      by_cases hp : p N
      · by_cases he : ((List.range N).filter p).length = k
        · simp [hp, he]
        · simp [hp, he]
          omega
      · simp [hp]

theorem symbolFor_canonical {L : List Nat} {w c : Nat} (ok : BuildOk L) (small : ∀ v ∈ L, v ≤ 15)
    (wLow : 1 ≤ w) (wHigh : w ≤ 15) (cLow : c < 2 ^ w) :
    ZlibFormat.symbolFor L w (ZlibFormat.reverseBits c w) =
      if ZlibFormat.firstCode L w ≤ c ∧ c < ZlibFormat.firstCode L w + countOf L w then
        some ((symsOfLength L w).getD (c - ZlibFormat.firstCode L w) 0)
      else none := by
  have hb := fc_bound ok wLow wHigh
  have hn := count_eq L w
  have hpred : (fun s => L.getD s 0 == w &&
      ZlibFormat.reverseBits (ZlibFormat.canonicalCode L s) w == ZlibFormat.reverseBits c w) =
      (fun s => P L w s &&
        (ZlibFormat.firstCode L w + ((List.range s).filter (P L w)).length == c)) := by
    funext s
    by_cases hs : P L w s
    · have hs' : L.getD s 0 = w := by simpa [P] using hs
      have hl : s < L.length := by
        if hl : s < L.length then exact hl else
        simp [List.getD, List.getElem?_eq_none (show L.length ≤ s by omega)] at hs'
        omega
      have hlt := prev_lt L w s hs hl
      have hcode : ZlibFormat.canonicalCode L s =
          ZlibFormat.firstCode L w + ((List.range s).filter (P L w)).length := by
        simp only [ZlibFormat.canonicalCode, hs', prev_eq L w s (by omega)]
      rw [hcode]
      simp only [hs, hs', beq_self_eq_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h; exact rev_inj (by omega) cLow h
      · intro h; rw [h]
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_and]
  unfold ZlibFormat.symbolFor
  rw [hpred]
  by_cases hf : ZlibFormat.firstCode L w ≤ c
  · have hpred2 : (fun s => P L w s &&
        (ZlibFormat.firstCode L w + ((List.range s).filter (P L w)).length == c)) =
        (fun s => P L w s && (((List.range s).filter (P L w)).length == c - ZlibFormat.firstCode L w)) := by
      funext s
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    rw [hpred2, find_eq]
    change (symsOfLength L w)[c - ZlibFormat.firstCode L w]? = _
    by_cases hc : c < ZlibFormat.firstCode L w + countOf L w
    · rw [if_pos ⟨hf, hc⟩, List.getElem?_eq_getElem (by omega)]
      simp [List.getD, List.getElem?_eq_getElem (show c - ZlibFormat.firstCode L w < (symsOfLength L w).length by omega)]
    · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]
  · rw [if_neg (by omega)]
    rw [List.find?_eq_none]
    intro s _
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro _; omega

end Meaning_SymbolForCanonical_
export Meaning_SymbolForCanonical_ (symbolFor_canonical)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_TinfDecodeFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem reverseBits_step (c b w : Nat) (hb : b ≤ 1) :
    ZlibFormat.reverseBits (2 * c + b) (w + 1) = ZlibFormat.reverseBits c w + b * 2 ^ w := by
  show (2 * c + b) % 2 * 2 ^ w + ZlibFormat.reverseBits ((2 * c + b) / 2) w = _
  have h1 : (2 * c + b) % 2 = b := by omega
  have h2 : (2 * c + b) / 2 = c := by omega
  rw [h1, h2]; omega

theorem symbolFor_none {L : List Nat} {w v : Nat} (h : countOf L w = 0) :
    ZlibFormat.symbolFor L w v = none := by
  unfold ZlibFormat.symbolFor
  rw [List.find?_eq_none]
  intro s hs
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro hget
  exfalso
  have hmem : ∀ x ∈ L, x ≠ w := by
    intro x hx hxw
    have : 0 < countOf L w := by
      unfold countOf
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, by simp [hxw]⟩))
    omega
  simp only [List.mem_range] at hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] at hget
  exact hmem _ (List.getElem_mem hs) hget

theorem loop_none {L : List Nat} (h : ∀ w, 2 ≤ w → countOf L w = 0) :
    ∀ k w obs rd, 1 ≤ w → ZlibFormat.decodeSymbolLoop L k w obs rd = none := by
  intro k
  induction k with
  | zero => intro w obs rd _; rfl
  | succ k ih =>
    intro w obs rd hw
    have hs : ∀ v, ZlibFormat.symbolFor L (w + 1) v = none :=
      fun v => symbolFor_none (h _ (by omega))
    simp only [ZlibFormat.decodeSymbolLoop]
    cases hr : rd.readBit with
    | none => rfl
    | some p => simp [hs, ih _ _ _ (show 1 ≤ w + 1 by omega)]

theorem count_two_le {L : List Nat} {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    countOf L a + countOf L b ≤ numCodes L := by
  induction L with
  | nil => simp [countOf, numCodes]
  | cons x L ih =>
    simp only [countOf, numCodes, List.filter_cons] at ih ⊢
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hx0 : x = 0 <;> simp_all <;> omega

/-- Codes of lengths `1..m`: tinf's `base` once it has passed length `m`. -/
def shorterCodes (L : List Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => shorterCodes L m + countOf L (m + 1)

theorem shorterCodes_cons (x : Nat) (L : List Nat) :
    ∀ m, shorterCodes (x :: L) m = shorterCodes L m + (if 1 ≤ x ∧ x ≤ m then 1 else 0) := by
  intro m
  induction m with
  | zero => simp [shorterCodes]; omega
  | succ m ih =>
    simp only [shorterCodes, ih, countOf, List.filter_cons]
    by_cases h1 : x = m + 1
    · subst h1
      have : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
      simp only [beq_self_eq_true, if_true, List.length_cons, if_neg this]
      rw [if_pos (by omega)]; omega
    · have h1' : (x == m + 1) = false := by simp [h1]
      simp only [h1', Bool.false_eq_true, if_false]
      by_cases h2 : 1 ≤ x ∧ x ≤ m
      · rw [if_pos h2, if_pos (by omega)]; omega
      · rw [if_neg h2, if_neg (by omega)]; omega

theorem shorterCodes_le (L : List Nat) (m : Nat) : shorterCodes L m ≤ numCodes L := by
  induction L with
  | nil =>
    induction m with
    | zero => simp [shorterCodes]
    | succ m ih => simp [shorterCodes, countOf] at ih ⊢; omega
  | cons x L ih =>
    rw [shorterCodes_cons]
    simp only [numCodes, List.filter_cons] at ih ⊢
    by_cases hx : x = 0
    · subst hx; simp; omega
    · have hx' : (x != 0) = true := by simp [hx]
      simp only [hx', if_true, List.length_cons]
      split <;> omega

theorem map_getD_range (L : List Nat) :
    (List.range L.length).map (fun i => L.getD i 0) = L := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem length_symsOfLength (L : List Nat) (w : Nat) :
    (symsOfLength L w).length = countOf L w := by
  unfold symsOfLength countOf
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  conv => rhs; rw [← map_getD_range L]
  rw [List.countP_map]
  rfl

theorem getD_append_left' (l l' : List Nat) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n 0 = l.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (l l' : List Nat) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n 0 = l'.getD (n - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The symbols of lengths `1..m`, in tinf's order: a prefix of `sortedSyms`. -/
def sortedUpTo (L : List Nat) (m : Nat) : List Nat :=
  (List.range m).flatMap fun l => symsOfLength L (l + 1)

theorem sortedUpTo_succ (L : List Nat) (m : Nat) : sortedUpTo L (m + 1) = sortedUpTo L m ++ symsOfLength L (m + 1) := by
  simp [sortedUpTo, List.range_succ, List.flatMap_append]

theorem length_sortedUpTo (L : List Nat) (m : Nat) : (sortedUpTo L m).length = shorterCodes L m := by
  induction m with
  | zero => simp [sortedUpTo, shorterCodes]
  | succ m ih => rw [sortedUpTo_succ, List.length_append, ih, length_symsOfLength]; rfl

theorem shorterCodes_mono (L : List Nat) (m : Nat) : ∀ n, shorterCodes L m ≤ shorterCodes L (m + n) := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ihn =>
    show shorterCodes L m ≤ shorterCodes L (m + n) + countOf L (m + n + 1)
    omega

theorem sortedUpTo_getD_mono (L : List Nat) (m j : Nat) (hj : j < shorterCodes L m) :
    ∀ n, (sortedUpTo L (m + n)).getD j 0 = (sortedUpTo L m).getD j 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, sortedUpTo_succ, getD_append_left' _ _ _ (by
      have := length_sortedUpTo L m
      have h2 := shorterCodes_mono L m n
      rw [length_sortedUpTo]; omega), ih]

theorem sortedSyms_getD (L : List Nat) (m j : Nat) (hm : m < 15) (hj : j < countOf L (m + 1)) :
    (sortedSyms L).getD (shorterCodes L m + j) 0 = (symsOfLength L (m + 1)).getD j 0 := by
  have hS : sortedSyms L = sortedUpTo L ((m + 1) + (14 - m)) := by
    unfold sortedSyms sortedUpTo; congr 2; omega
  rw [hS, sortedUpTo_getD_mono L (m + 1) _ (by simp only [shorterCodes]; omega), sortedUpTo_succ,
    getD_append_right' _ _ _ (by rw [length_sortedUpTo]; omega)]
  rw [length_sortedUpTo]; congr 1; omega

theorem readBit_some {bits : List Nat} {p b : Nat} {nxt : ZlibFormat.Reader}
    (h : (ZlibFormat.Reader.mk bits p).readBit = some (b, nxt)) :
    bits[p]? = some b ∧ b ≤ 1 ∧ nxt = ⟨bits, p + 1⟩ := by
  simp only [ZlibFormat.Reader.readBit] at h
  cases hb : bits[p]? with
  | none => simp [hb] at h
  | some b' =>
    simp only [hb] at h
    by_cases hle : b' ≤ 1
    · simp [hle] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hle, rfl⟩
    · simp [hle, guard, failure] at h

/-- The loop invariant: after `w` bits forming the code `c`, `2 * offs = 2 * c - firstCode L (w + 1)`
and `base` counts the codes of lengths `1..w`; in the single-code case the loop is still at `w = 0`. -/
theorem loop_main {L : List Nat} {t : Huff} {bits : List Nat} {bit : Nat → Nat}
    {sym : Nat} {r : ZlibFormat.Reader}
    (shape : TreeShape L t) (ok : BuildOk L) (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288)
    (agree : ∀ i, i < bits.length → bits.getD i 0 = bit i)
    (single1 : numCodes L = 1 → countOf L 1 = 1) :
    ∀ k w (c : Nat) p (base offs : Int) fuel, w + k ≤ 15 → k ≤ fuel → c < 2 ^ w → 0 ≤ offs →
      offs * 2 + (ZlibFormat.firstCode L (w + 1) : Int) = 2 * (c : Int) → base = (shorterCodes L w : Int) →
      (numCodes L = 1 → w = 0) →
      ZlibFormat.decodeSymbolLoop L k w (ZlibFormat.reverseBits c w) ⟨bits, p⟩ = some (sym, r) →
      tinfDecodeLoop t bit fuel base offs (w + 1) p = some ((sym : Int), r.pos) ∧ r.bits = bits := by
  intro k
  induction k with
  | zero => intro w c p base offs fuel _ _ _ _ _ _ _ hdec; simp [ZlibFormat.decodeSymbolLoop] at hdec
  | succ k ih =>
    intro w c p base offs fuel hk hf hc hoffs hrel hbase hsing hdec
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [ZlibFormat.decodeSymbolLoop] at hdec
    cases hr : (ZlibFormat.Reader.mk bits p).readBit with
    | none => simp [hr] at hdec
    | some bn =>
      obtain ⟨b, nxt⟩ := bn
      obtain ⟨hbp, hb1, rfl⟩ := readBit_some hr
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at hdec
      have hplt : p < bits.length := by
        rcases Nat.lt_or_ge p bits.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hbp
      have hbit : bit p = b := by
        rw [← agree p hplt, List.getD_eq_getElem?_getD, hbp]; rfl
      rw [← reverseBits_step c b w hb1] at hdec
      have hc' : 2 * c + b < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
      rw [symbolFor_canonical ok small (by omega) (by omega) hc'] at hdec
      have hcount : ∀ l, 1 ≤ l → l ≤ 15 → t.count l =
          if numCodes L = 1 ∧ l = 1 then 2 else (countOf L l : Int) := shape.1
      simp only [tinfDecodeLoop]
      rw [if_neg (by omega), hbit]
      have hoff' : 2 * offs + (b : Int) = ((2 * c + b : Nat) : Int) - ZlibFormat.firstCode L (w + 1) := by
        push_cast; omega
      have hnum : numCodes L ≤ L.length := List.length_filter_le _ _
      by_cases hcond : ZlibFormat.firstCode L (w + 1) ≤ 2 * c + b ∧
          2 * c + b < ZlibFormat.firstCode L (w + 1) + countOf L (w + 1)
      · rw [if_pos hcond] at hdec
        simp only [Option.some.injEq, Prod.mk.injEq, pure] at hdec
        obtain ⟨hsym, rfl⟩ := hdec
        have hj : 2 * c + b - ZlibFormat.firstCode L (w + 1) < countOf L (w + 1) := by omega
        have hcge : (countOf L (w + 1) : Int) ≤ t.count (w + 1) := by
          rw [hcount (w + 1) (by omega) (by omega)]
          by_cases h : numCodes L = 1 ∧ w + 1 = 1
          · rw [if_pos h]
            have := single1 h.1
            rw [h.2]; omega
          · rw [if_neg h]; exact Int.le_refl _
        have hoffs_eq : 2 * offs + (b : Int) = ((2 * c + b - ZlibFormat.firstCode L (w + 1) : Nat) : Int) := by
          omega
        rw [if_pos (by omega)]
        have hcum : shorterCodes L w + (2 * c + b - ZlibFormat.firstCode L (w + 1)) < numCodes L := by
          have := shorterCodes_le L (w + 1)
          simp only [shorterCodes] at this
          omega
        rw [if_pos (by omega)]
        have htn : (base + (2 * offs + (b : Int))).toNat = shorterCodes L w + (2 * c + b - ZlibFormat.firstCode L (w + 1)) := by
          omega
        rw [htn, shape.2 _ hcum, sortedSyms_getD L w _ (by omega) hj, hsym]
        exact ⟨rfl, rfl⟩
      · rw [if_neg hcond] at hdec
        by_cases hs : numCodes L = 1
        · have hw0 := hsing hs
          have h1 := single1 hs
          have hz : ∀ w', 2 ≤ w' → countOf L w' = 0 := fun w' hw' => by
            have := count_two_le (L := L) (a := 1) (b := w') (by omega) (by omega) (by omega)
            omega
          rw [loop_none hz _ _ _ _ (by omega)] at hdec
          cases hdec
        · have hcnt_eq : t.count (w + 1) = countOf L (w + 1) := by
            rw [hcount (w + 1) (by omega) (by omega), if_neg (fun h => hs h.1)]
          have hge : ZlibFormat.firstCode L (w + 1) ≤ 2 * c + b := by omega
          have hnot : ¬ (2 * c + b < ZlibFormat.firstCode L (w + 1) + countOf L (w + 1)) :=
            fun h => hcond ⟨hge, h⟩
          rw [if_neg (by rw [hcnt_eq]; omega)]
          refine ih (w + 1) (2 * c + b) (p + 1) _ _ fuel (by omega) (by omega) hc' (by omega) ?_ ?_
            (fun h => absurd h hs) hdec
          · have hfc : ZlibFormat.firstCode L (w + 1 + 1) =
                (ZlibFormat.firstCode L (w + 1) + countOf L (w + 1)) * 2 := rfl
            rw [hfc, hcnt_eq]
            push_cast
            omega
          · rw [hcnt_eq, hbase]
            simp only [shorterCodes]
            push_cast
            omega

theorem tinfDecode_format {L : List Nat} {t : Huff} {bits : List Nat} {bit : Nat → Nat}
    {pos sym : Nat} {r : ZlibFormat.Reader}
    (shape : TreeShape L t) (ok : BuildOk L) (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288)
    (agree : ∀ i, i < bits.length → bits.getD i 0 = bit i)
    (decoded : ZlibFormat.decodeSymbol L ⟨bits, pos⟩ = some (sym, r)) :
    tinfDecode t bit pos = some ((sym : Int), r.pos) ∧ r.bits = bits := by
  have single1 : numCodes L = 1 → countOf L 1 = 1 := by
    intro h
    obtain ⟨_, _, _, h3⟩ := ok
    exact Decidable.byContradiction fun hne => h3 ⟨h, hne⟩
  exact loop_main shape ok small size agree single1 15 0 0 pos 0 0 16 (by omega) (by omega)
    (by decide) (Int.le_refl _) (by simp [ZlibFormat.firstCode]) (by simp [shorterCodes]) (fun _ => rfl) decoded

end Meaning_TinfDecodeFormat_
export Meaning_TinfDecodeFormat_ (tinfDecode_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeSymFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem symbolFor_len {L : List Nat} {w v s : Nat} (hw : w ≠ 0)
    (h : ZlibFormat.symbolFor L w v = some s) : L.getD s 0 ≠ 0 := by
  unfold ZlibFormat.symbolFor at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  omega

theorem loop_facts {L : List Nat} :
    ∀ (fuel w obs : Nat) (rd : ZlibFormat.Reader) (sym : Nat) (r : ZlibFormat.Reader),
      ZlibFormat.decodeSymbolLoop L fuel w obs rd = some (sym, r) →
      r.pos ≤ rd.bits.length ∧ L.getD sym 0 ≠ 0 ∧ r.bits = rd.bits ∧ rd.pos ≤ r.pos := by
  intro fuel
  induction fuel with
  | zero => intro w obs rd sym r h; simp [ZlibFormat.decodeSymbolLoop] at h
  | succ fuel ih =>
    intro w obs rd sym r h
    simp only [ZlibFormat.decodeSymbolLoop] at h
    cases hb : rd.readBit with
    | none => simp [hb] at h
    | some p =>
      obtain ⟨bit, next⟩ := p
      have hnext : next.bits = rd.bits ∧ next.pos = rd.pos + 1 ∧ rd.pos < rd.bits.length := by
        unfold ZlibFormat.Reader.readBit at hb
        cases hg : rd.bits[rd.pos]? with
        | none => simp [hg] at hb
        | some b =>
          have hlt : rd.pos < rd.bits.length := by
            rcases List.getElem?_eq_some_iff.mp hg with ⟨hl, _⟩; exact hl
          by_cases hb1 : b ≤ 1
          · simp [hg, hb1, guard, failure] at hb
            obtain ⟨_, rfl⟩ := hb
            exact ⟨rfl, rfl, hlt⟩
          · simp [hg, hb1, guard, failure] at hb
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      cases hs : ZlibFormat.symbolFor L (w + 1) (obs + bit * 2 ^ w) with
      | some s =>
        simp [hs] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, symbolFor_len (by omega) hs, hnext.1, by omega⟩
      | none =>
        simp only [hs] at h
        have := ih _ _ _ _ _ h
        rw [hnext.1] at this
        exact ⟨by omega, this.2.1, this.2.2.1, by omega⟩

theorem decodeSym_format {srcBase : Int} {src contents : List Int} {h : Hdr} {pos : Nat}
    {L bits : List Nat} {t : Huff} {sym : Nat} {r : ZlibFormat.Reader}
    (reader : ReaderAt srcBase src h pos) (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (agree : BitsAgree src bits)
    (shape : TreeShape L t) (ok : BuildOk L) (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288)
    (decoded : ZlibFormat.decodeSymbol L ⟨bits, pos⟩ = some (sym, r)) :
    ∃ h', decodeSymM contents h t = some ((sym : Int), h') ∧ ReaderAt srcBase src h' r.pos ∧
      r = ⟨bits, r.pos⟩ ∧ r.pos ≤ bits.length ∧ L.getD sym 0 ≠ 0 ∧ h'.overflow = 0 ∧
      h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
  obtain ⟨td, hbits⟩ := tinfDecode_format (bit := vbit src) shape ok small size agree.2 decoded
  obtain ⟨h', hm, hr, hs, hd, he⟩ := decodeSymM_reader reader bytes source srcNonneg td
  have lf := loop_facts 15 0 0 _ _ _ decoded
  simp only at lf
  refine ⟨h', hm, hr, ?_, lf.1, lf.2.1, ?_, hs, hd, he⟩
  · cases r; simp_all
  · obtain ⟨_, hb0, hb7, hmod, _, hov, _⟩ := hr
    rw [hov]
    have := agree.1
    have : ¬ src.length < (r.pos + h'.bitcount.toNat) / 8 := by omega
    simp [this]

end Meaning_DecodeSymFormat_
export Meaning_DecodeSymFormat_ (decodeSym_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FormatPrefix_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem readBit_bits {r r' : ZlibFormat.Reader} {b : Nat}
    (h : r.readBit = some (b, r')) : r'.bits = r.bits := by
  unfold ZlibFormat.Reader.readBit at h
  cases hb : r.bits[r.pos]? with
  | none => simp [hb] at h
  | some v =>
      by_cases hv : v ≤ 1
      · simp [hb, hv, _root_.guard] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      · simp [hb, hv, _root_.guard, Alternative.failure] at h

theorem readBits_bits {n v : Nat} {r r' : ZlibFormat.Reader}
    (h : r.readBits n = some (v, r')) : r'.bits = r.bits := by
  induction n generalizing r r' v with
  | zero =>
      simp [ZlibFormat.Reader.readBits] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | succ n ih =>
      simp only [ZlibFormat.Reader.readBits] at h
      cases h1 : r.readBit with
      | none => simp [h1] at h
      | some p =>
          rcases p with ⟨lo, nx⟩
          cases h2 : nx.readBits n with
          | none => simp [h1, h2] at h
          | some q =>
              rcases q with ⟨hi, fin⟩
              simp [h1, h2] at h
              rcases h with ⟨rfl, rfl⟩
              exact (ih h2).trans (readBit_bits h1)

theorem readBytes_bits {n : Nat} {v : List Nat} {r r' : ZlibFormat.Reader}
    (h : r.readBytes n = some (v, r')) : r'.bits = r.bits := by
  induction n generalizing r r' v with
  | zero =>
      simp [ZlibFormat.Reader.readBytes] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | succ n ih =>
      simp only [ZlibFormat.Reader.readBytes] at h
      cases h1 : r.readBits 8 with
      | none => simp [h1] at h
      | some p =>
          rcases p with ⟨lo, nx⟩
          cases h2 : ZlibFormat.Reader.readBytes n nx with
          | none => simp [h1, h2] at h
          | some q =>
              rcases q with ⟨hi, fin⟩
              simp [h1, h2] at h
              rcases h with ⟨rfl, rfl⟩
              exact (ih h2).trans (readBits_bits h1)

theorem decodeSymbolLoop_bits {L : List Nat} {fuel w o s : Nat}
    {r r' : ZlibFormat.Reader}
    (h : ZlibFormat.decodeSymbolLoop L fuel w o r = some (s, r')) :
    r'.bits = r.bits := by
  induction fuel generalizing w o r r' s with
  | zero => simp [ZlibFormat.decodeSymbolLoop] at h
  | succ fuel ih =>
      simp only [ZlibFormat.decodeSymbolLoop] at h
      cases h1 : r.readBit with
      | none => simp [h1] at h
      | some p =>
          rcases p with ⟨b, nx⟩
          cases hf : ZlibFormat.symbolFor L (w + 1) (o + b * 2 ^ w) with
          | some fs =>
              simp [h1, hf] at h
              rcases h with ⟨rfl, rfl⟩
              exact readBit_bits h1
          | none =>
              simp [h1, hf] at h
              exact (ih h).trans (readBit_bits h1)

theorem decodeSymbol_bits {L : List Nat} {s : Nat} {r r' : ZlibFormat.Reader}
    (h : ZlibFormat.decodeSymbol L r = some (s, r')) : r'.bits = r.bits :=
  decodeSymbolLoop_bits h

theorem copyDistance_prefix {n d : Nat} {out o : List Nat}
    (h : ZlibFormat.copyDistance n d out = some o) : out <+: o := by
  induction n generalizing out with
  | zero =>
      simp [ZlibFormat.copyDistance] at h
      subst h
      exact List.prefix_refl _
  | succ n ih =>
      simp only [ZlibFormat.copyDistance] at h
      by_cases hd : 0 < d ∧ d ≤ out.length
      · simp [hd, _root_.guard] at h
        exact (List.prefix_append _ _).trans (ih h)
      · simp [hd, _root_.guard, Alternative.failure] at h

theorem readCodeLengthAlphabet_bits {n i : Nat} {r r' : ZlibFormat.Reader}
    {ls res : List Nat}
    (h : ZlibFormat.readCodeLengthAlphabet n i r ls = some (res, r')) :
    r'.bits = r.bits := by
  induction n generalizing i r r' ls res with
  | zero =>
      simp [ZlibFormat.readCodeLengthAlphabet] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | succ n ih =>
      simp only [ZlibFormat.readCodeLengthAlphabet] at h
      cases h1 : r.readBits 3 with
      | none => simp [h1] at h
      | some p =>
          rcases p with ⟨w, nx⟩
          simp [h1] at h
          exact (ih h).trans (readBits_bits h1)

theorem readEncodedLengths_bits {alphabet : List Nat}
    {limit fuel : Nat} {reader final : ZlibFormat.Reader} {values result : List Nat}
    (decoded : ZlibFormat.readEncodedLengths alphabet limit fuel reader values =
      some (result, final)) :
    final.bits = reader.bits := by
  induction fuel generalizing reader final values result with
  | zero => simp [ZlibFormat.readEncodedLengths] at decoded
  | succ fuel ih =>
      simp only [ZlibFormat.readEncodedLengths] at decoded
      by_cases complete : values.length = limit
      · simp [complete] at decoded
        rcases decoded with ⟨rfl, rfl⟩
        rfl
      · simp [complete] at decoded
        cases symbolRead : ZlibFormat.decodeSymbol alphabet reader with
        | none => simp [symbolRead] at decoded
        | some pair =>
            rcases pair with ⟨symbol, next⟩
            have symbolBits := decodeSymbol_bits symbolRead
            by_cases literal : symbol ≤ 15
            · simp [symbolRead, literal] at decoded
              exact (ih decoded).trans symbolBits
            · by_cases previous : symbol = 16
              · simp [symbolRead, previous] at decoded
                by_cases valuesEmpty : values = []
                · simp [valuesEmpty, _root_.guard, Alternative.failure]
                    at decoded
                · simp [valuesEmpty] at decoded
                  cases extraRead : next.readBits 2 with
                  | none => simp [extraRead] at decoded
                  | some pair =>
                      rcases pair with ⟨extra, afterExtra⟩
                      simp [extraRead] at decoded
                      by_cases fits : values.length + (extra + 3) ≤ limit
                      · simp [ZlibFormat.appendRepeated, fits] at decoded
                        exact (ih decoded).trans
                          ((readBits_bits extraRead).trans symbolBits)
                      · simp [ZlibFormat.appendRepeated, fits] at decoded
              · by_cases zeroShort : symbol = 17
                · simp [symbolRead, zeroShort] at decoded
                  cases extraRead : next.readBits 3 with
                  | none => simp [extraRead] at decoded
                  | some pair =>
                      rcases pair with ⟨extra, afterExtra⟩
                      simp [extraRead] at decoded
                      cases appended : ZlibFormat.appendRepeated values 0 (extra + 3)
                          limit with
                      | none => simp [appended] at decoded
                      | some extended =>
                          simp [appended] at decoded
                          exact (ih decoded).trans
                            ((readBits_bits extraRead).trans symbolBits)
                · by_cases zeroLong : symbol = 18
                  · simp [symbolRead, zeroLong] at decoded
                    cases extraRead : next.readBits 7 with
                    | none => simp [extraRead] at decoded
                    | some pair =>
                        rcases pair with ⟨extra, afterExtra⟩
                        simp [extraRead] at decoded
                        cases appended : ZlibFormat.appendRepeated values 0 (extra + 11)
                            limit with
                        | none => simp [appended] at decoded
                        | some extended =>
                            simp [appended] at decoded
                            exact (ih decoded).trans
                              ((readBits_bits extraRead).trans symbolBits)
                  · simp [symbolRead, literal, previous, zeroShort, zeroLong]
                      at decoded

theorem readDynamicTrees_bits {r : ZlibFormat.Reader} {Llit Ldist : List Nat}
    {rF : ZlibFormat.Reader}
    (h : ZlibFormat.readDynamicTrees r = some (Llit, Ldist, rF)) : rF.bits = r.bits := by
  unfold ZlibFormat.readDynamicTrees at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a1, r1⟩, h1, ⟨a2, r2⟩, h2, ⟨a3, r3⟩, h3, _, _, _, _, ⟨al, r4⟩, h4, _, _,
    ⟨ls, r5⟩, h5, _, _, _, _, _, _, h6⟩ := h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h6
  obtain ⟨-, -, rfl⟩ := h6
  exact (readEncodedLengths_bits h5).trans ((readCodeLengthAlphabet_bits h4).trans
    ((readBits_bits h3).trans ((readBits_bits h2).trans (readBits_bits h1))))

theorem decodeCompressed_spec {literal distance : List Nat}
    {fuel : Nat} {reader final : ZlibFormat.Reader} {output plain : List Nat}
    (decoded : ZlibFormat.decodeCompressed literal distance fuel reader output =
      some (plain, final)) :
    output <+: plain ∧ final.bits = reader.bits := by
  induction fuel generalizing reader final output plain with
  | zero => simp [ZlibFormat.decodeCompressed] at decoded
  | succ fuel ih =>
      simp only [ZlibFormat.decodeCompressed] at decoded
      cases symbolRead : ZlibFormat.decodeSymbol literal reader with
      | none => simp [symbolRead] at decoded
      | some pair =>
          rcases pair with ⟨symbol, afterSymbol⟩
          have symbolBits := decodeSymbol_bits symbolRead
          by_cases literalSymbol : symbol < 256
          · simp [symbolRead, literalSymbol] at decoded
            obtain ⟨hp, hb⟩ := ih decoded
            exact ⟨(List.prefix_append _ _).trans hp, hb.trans symbolBits⟩
          · by_cases endSymbol : symbol = 256
            · simp [symbolRead, endSymbol] at decoded
              rcases decoded with ⟨rfl, rfl⟩
              exact ⟨List.prefix_refl _, symbolBits⟩
            · by_cases symbolBound : symbol ≤ 285
              · simp [symbolRead, literalSymbol, endSymbol, symbolBound,
                    _root_.guard] at decoded
                cases lengthRead : afterSymbol.readBits
                    ((ZlibFormat.lengthExtra[symbol - 257]?).getD 0) with
                | none => simp [lengthRead] at decoded
                | some pair =>
                    rcases pair with ⟨lengthOffset, afterLength⟩
                    simp [lengthRead] at decoded
                    cases distanceRead : ZlibFormat.decodeSymbol distance afterLength with
                    | none => simp [distanceRead] at decoded
                    | some pair =>
                        rcases pair with ⟨distanceSymbol, afterDistance⟩
                        simp [distanceRead] at decoded
                        by_cases distanceBound : distanceSymbol < 30
                        · simp [distanceBound] at decoded
                          cases offsetRead : afterDistance.readBits
                              ((ZlibFormat.distanceExtra[distanceSymbol]?).getD 0) with
                          | none => simp [offsetRead] at decoded
                          | some pair =>
                              rcases pair with ⟨distanceOffset, afterOffset⟩
                              simp [offsetRead] at decoded
                              cases copied : ZlibFormat.copyDistance
                                  (((ZlibFormat.lengthBase[symbol - 257]?).getD 0) +
                                    lengthOffset)
                                  (((ZlibFormat.distanceBase[distanceSymbol]?).getD 0) +
                                    distanceOffset) output with
                              | none => simp [copied] at decoded
                              | some nextOutput =>
                                  simp [copied] at decoded
                                  obtain ⟨hp, hb⟩ := ih decoded
                                  exact ⟨(copyDistance_prefix copied).trans hp,
                                    hb.trans ((readBits_bits offsetRead).trans
                                      ((decodeSymbol_bits distanceRead).trans
                                        ((readBits_bits lengthRead).trans symbolBits)))⟩
                        · simp [distanceBound] at decoded
                          change (none : Option (List Nat × ZlibFormat.Reader)) =
                            some (plain, final) at decoded
                          cases decoded
              · simp [symbolRead, literalSymbol, endSymbol, symbolBound, _root_.guard,
                  Alternative.failure] at decoded

theorem decodeStored_spec {r : ZlibFormat.Reader} {out outF : List Nat}
    {rF : ZlibFormat.Reader}
    (h : ZlibFormat.decodeStored r out = some (outF, rF)) :
    out <+: outF ∧ rF.bits = r.bits := by
  unfold ZlibFormat.decodeStored at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a1, r1⟩, h1, ⟨a2, r2⟩, h2, _, _, ⟨bs, r3⟩, h3, h4⟩ := h
  dsimp only at h2 h3
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨List.prefix_append _ _, (readBytes_bits h3).trans ((readBits_bits h2).trans
    ((readBits_bits h1).trans rfl))⟩

theorem decodeBlocks_spec {fuel : Nat} {r : ZlibFormat.Reader} {out outF : List Nat}
    {rF : ZlibFormat.Reader}
    (h : ZlibFormat.decodeBlocks fuel r out = some (outF, rF)) :
    out <+: outF ∧ rF.bits = r.bits := by
  induction fuel generalizing r out with
  | zero => simp [ZlibFormat.decodeBlocks] at h
  | succ fuel ih =>
      simp only [ZlibFormat.decodeBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨fl, r1⟩, h1, ⟨bt, r2⟩, h2, h⟩ := h
      dsimp only at h2 h
      have hb : r2.bits = r.bits := (readBits_bits h2).trans (readBits_bits h1)
      have fin : ∀ (no : List Nat) (nr : ZlibFormat.Reader), out <+: no → nr.bits = r.bits →
          (if fl = 1 then pure (no, nr)
            else if fl = 0 then ZlibFormat.decodeBlocks fuel nr no else none) = some (outF, rF) →
          out <+: outF ∧ rF.bits = r.bits := by
        intro no nr hp hq hk
        split at hk
        · simp only [pure, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact ⟨hp, hq⟩
        · split at hk
          · obtain ⟨hp', hq'⟩ := ih hk
            exact ⟨hp.trans hp', hq'.trans hq⟩
          · cases hk
      by_cases b0 : bt = 0
      · rw [if_pos b0, Option.bind_eq_some_iff] at h
        obtain ⟨⟨no, nr⟩, hx, hk⟩ := h
        obtain ⟨hp, hq⟩ := decodeStored_spec hx
        exact fin no nr hp (hq.trans hb) hk
      by_cases b1 : bt = 1
      · rw [if_neg b0, if_pos b1, Option.bind_eq_some_iff] at h
        obtain ⟨⟨no, nr⟩, hx, hk⟩ := h
        obtain ⟨hp, hq⟩ := decodeCompressed_spec hx
        exact fin no nr hp (hq.trans hb) hk
      by_cases b2 : bt = 2
      · rw [if_neg b0, if_neg b1, if_pos b2, Option.bind_eq_some_iff] at h
        obtain ⟨⟨l, d, at'⟩, ht, h⟩ := h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨⟨no, nr⟩, hx, hk⟩ := h
        obtain ⟨hp, hq⟩ := decodeCompressed_spec hx
        exact fin no nr hp (hq.trans ((readDynamicTrees_bits ht).trans hb)) hk
      simp [b0, b1, b2] at h

theorem format_prefix :
    (∀ (L D : List Nat) (fuel : Nat) (r : ZlibFormat.Reader) (out outF : List Nat)
        (rF : ZlibFormat.Reader),
      ZlibFormat.decodeCompressed L D fuel r out = some (outF, rF) → out <+: outF ∧ rF.bits = r.bits) ∧
    (∀ (r : ZlibFormat.Reader) (out outF : List Nat) (rF : ZlibFormat.Reader),
      ZlibFormat.decodeStored r out = some (outF, rF) → out <+: outF ∧ rF.bits = r.bits) ∧
    (∀ (fuel : Nat) (r : ZlibFormat.Reader) (out outF : List Nat) (rF : ZlibFormat.Reader),
      ZlibFormat.decodeBlocks fuel r out = some (outF, rF) → out <+: outF ∧ rF.bits = r.bits) ∧
    (∀ (r : ZlibFormat.Reader) (Llit Ldist : List Nat) (rF : ZlibFormat.Reader),
      ZlibFormat.readDynamicTrees r = some (Llit, Ldist, rF) → rF.bits = r.bits) :=
  ⟨fun _ _ _ _ _ _ _ h => decodeCompressed_spec h,
   fun _ _ _ _ h => decodeStored_spec h,
   fun _ _ _ _ _ h => decodeBlocks_spec h,
   fun _ _ _ _ h => readDynamicTrees_bits h⟩

end Meaning_FormatPrefix_
export Meaning_FormatPrefix_ (format_prefix)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockStepLiteral_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem cell_of_slice {c L : List Int} {b : Int} {i : Nat} (hb : 0 ≤ b)
    (hs : slice c b L.length = L) (hi : i < L.length) : cell c (b + i) = L.getD i 0 := by
  have := congrArg (fun l => l.getD i 0) hs
  simp only [slice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] at this
  simp only [cell, List.getD_eq_getElem?_getD, show (b + i).toNat = b.toNat + i by omega]
  rw [← this]; simp [hi]

theorem slice_of_cells {c L : List Int} {b : Int} (hb : 0 ≤ b)
    (fits : b.toNat + L.length ≤ c.length)
    (h : ∀ i, i < L.length → cell c (b + i) = L.getD i 0) : slice c b L.length = L := by
  apply List.ext_getElem
  · simp [slice]; omega
  · intro i h1 h2
    have := h i h2
    simp only [cell, List.getD_eq_getElem?_getD, show (b + i).toNat = b.toNat + i by omega] at this
    simp only [slice, List.getElem_take, List.getElem_drop]
    rw [List.getElem?_eq_getElem (by omega)] at this
    rw [List.getElem?_eq_getElem h2] at this
    simpa using this

theorem cell_setCell {c : List Int} {a x v : Int} (ha : 0 ≤ a) (hx : 0 ≤ x) (hl : a.toNat < c.length) :
    cell (setCell c a v) x = if x = a then v else cell c x := by
  unfold cell setCell
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : x = a
  · subst e; simp [hl]
  · have : ¬ a.toNat = x.toNat := by omega
    simp [e, this]

theorem slt256 {s : Nat} (h : s ≤ 256) : BV.relation 32 .slt (s : Int) 256 = decide (s < 256) := by
  bv_omega

theorem eq256 {s : Nat} (h : s ≤ 256) : BV.relation 32 .eq (s : Int) 256 = decide (s = 256) := by
  bv_omega

theorem norm8 {s : Nat} (h : s < 256) : BV.norm 8 (s : Int) = s := by
  bv_omega

theorem blockStepLiteral_format {e : InflateEnv} {lt dt : Huff} {Llit Ldist bits : List Nat}
    {contents : List Int} {step : BlockStep} {pos : Nat} {out : List Int} {fuel : Nat}
    {outF : List Nat} {rF : ZlibFormat.Reader} {sym : Nat} {next : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (trees : BlockTrees lt dt Llit Ldist) (agree : BitsAgree e.src bits)
    (stepped : blockStepM lt dt e.d contents = some step)
    (decoded : ZlibFormat.decodeSymbol Llit ⟨bits, pos⟩ = some (sym, next)) (notMatch : sym ≤ 256)
    (format : ZlibFormat.decodeCompressed Llit Ldist (fuel + 1) ⟨bits, pos⟩ (out.map Int.toNat) =
      some (outF, rF)) :
    StepAgrees e Llit Ldist bits fuel outF rF step := by
  have envOk := env
  unfold EnvOk at envOk
  obtain ⟨srcBytes, cap0, _, ff, srcD, ffDest, destD, disj, fitsStart, srcSlice, _, hdr0⟩ := envOk
  have ffNonneg : (0 : Int) ≤ StaticMemory.firstFree := by
    unfold StaticMemory.firstFree StaticMemory.distBaseAddr StaticMemory.distBitsAddr
      StaticMemory.lengthBaseAddr StaticMemory.lengthBitsAddr StaticMemory.clcidxAddr
    omega
  have sizeGe : hdrCells ≤ Data.size := by decide
  have hc8 : hdrCells = 8 := rfl
  obtain ⟨len, ⟨_, _, ds, de, _, sane⟩, frame⟩ := framed
  rw [hdr0] at ds de frame
  simp only at ds de frame
  obtain ⟨_, _, _, _, destLe⟩ := sane
  obtain ⟨reader, outBytes, destEq, outSlice⟩ := tracks
  obtain ⟨shape, ok, small, size, _⟩ := trees
  have source : slice contents e.srcBase e.src.length = e.src := by
    apply slice_of_cells (by omega) (by unfold Disjoint at disj; omega)
    intro i hi
    rw [frame _ (by omega) (by omega) (by unfold Disjoint at disj; omega)]
    exact cell_of_slice (by omega) srcSlice hi
  obtain ⟨h', hm, hr, hnext, hle, _, hov, hds, hd, hde⟩ :=
    decodeSym_format reader srcBytes source (by omega) agree shape ok small size decoded
  unfold blockStepM at stepped
  split at stepped
  · simp [hm] at *
  rename_i sym' h1 heq
  rw [hm] at heq
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [ZlibFormat.decodeCompressed, decoded] at format
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at format
  have hz : BV.relation 32 .eq (BV.norm 32 h'.overflow) 0 = true := by
    rw [hov]; rfl
  rw [hz, slt256 notMatch, eq256 notMatch] at stepped
  have fits : e.d + hdrCells ≤ contents.length := by rw [len]; omega
  have dNonneg : 0 ≤ e.d := by omega
  by_cases hlt : sym < 256
  · simp only [hlt, if_true] at format
    have pre := (format_prefix.1 _ _ _ _ _ _ _ format).1
    have plen := pre.length_le
    simp only [List.length_append, List.length_map, List.length_singleton] at plen
    by_cases hfull : h'.dest = h'.destEnd
    · rw [if_neg (by decide), if_pos (by simpa using hlt), if_pos hfull] at stepped
      cases Option.some.inj stepped
      right
      exact ⟨rfl, by omega⟩
    · rw [if_neg (by decide), if_pos (by simpa using hlt), if_neg hfull] at stepped
      cases Option.some.inj stepped
      rw [norm8 hlt]
      have destLt : h'.dest < h'.destEnd := by omega
      have setLen : (setCell contents h'.dest (sym : Int)).length = contents.length := by
        simp [setCell]
      have hdrNew := Support.hdrOf_putHdr (h := { h' with dest := h'.dest + 1 }) dNonneg
        (contents := setCell contents h'.dest (sym : Int)) (by rw [setLen]; exact fits)
      refine ⟨next.pos, out ++ [(sym : Int)], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hdrNew]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hr
        exact ⟨r1, r2, r3, r4, r5, r6, r7⟩
      · intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | hv
        · exact outBytes v hv
        · subst hv; omega
      · rw [hdrNew]; simp only [List.length_append, List.length_singleton]; push_cast; omega
      · have hl : ((out ++ [(sym : Int)]).length : Int) = out.length + 1 := by simp
        rw [hl]
        unfold putHdr
        rw [Support.slice_writeBlock_apart dNonneg (by simp [Hdr.cells] at *; omega) (by omega)
          (by simp [Hdr.cells]; unfold Disjoint; omega)]
        have := slice_of_cells (c := setCell contents h'.dest (sym : Int)) (L := out ++ [(sym : Int)])
          (b := e.destBase) (by omega) (by rw [setLen]; simp; omega) ?_
        · simpa using this
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        rw [cell_setCell (by omega) (by omega) (by omega)]
        by_cases hin : i < out.length
        · rw [if_neg (by omega), cell_of_slice (by omega) outSlice hin]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hin]
        · have : i = out.length := by omega
          subst this
          rw [if_pos (by omega)]
          simp
      · rw [hnext] at format
        simpa using format
  · have h256 : sym = 256 := by omega
    simp only [h256, if_true] at format
    obtain ⟨rfl, rfl⟩ := format
    rw [if_neg (by decide), if_neg (by simpa using hlt), if_pos (by simpa using h256)] at stepped
    cases Option.some.inj stepped
    have hback : (out.map Int.toNat).map Int.ofNat = out := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id out]
      apply List.map_congr_left
      intro v hv
      have := outBytes v hv
      simp only [Function.comp_apply, id_eq, Int.ofNat_eq_natCast]
      omega
    left
    rw [hback]
    have hdrSame := Support.hdrOf_putHdr (h := h') dNonneg fits
    refine ⟨rfl, ?_, outBytes, ?_, ?_⟩
    · rw [hdrSame]; exact hr
    · rw [hdrSame, hd, destEq]
    · unfold putHdr
      rw [Support.slice_writeBlock_apart dNonneg (by simp [Hdr.cells] at *; omega) (by omega)
        (by simp [Hdr.cells]; unfold Disjoint; omega)]
      exact outSlice

end Meaning_BlockStepLiteral_
export Meaning_BlockStepLiteral_ (blockStepLiteral_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_CopyMatchFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem cm_norm_of_range {w : Nat} {v : Int} (lo : 0 ≤ v) (hi : v < 2 ^ w) :
    BV.norm w v = v := by
  bv_omega

theorem cm_norm32_eq (value : Int) : BV.norm 32 value = value % 4294967296 := by
  bv_omega

theorem cm_sint32_eq (value : Int) :
    sint32 value = (value + 2147483648) % 4294967296 - 2147483648 := by
  simp only [sint32, cm_norm32_eq]

theorem cm_binaryTotal_sub (width : Nat) (left right : Int) :
    BV.binaryTotal width .sub left right = (left - right) % 2 ^ width := by
  bv_omega

theorem cm_sub32 {i offs : Int} (i0 : 0 ≤ i) (i1 : i < 2147483648) (o0 : 1 ≤ offs)
    (o1 : offs ≤ 32768) : sint32 (BV.binaryTotal 32 .sub i offs) = i - offs := by
  rw [cm_sint32_eq, cm_binaryTotal_sub]
  have e : (2 : Int) ^ 32 = 4294967296 := rfl
  rw [e]
  omega

theorem cm_sint32_small {v : Int} (lo : 0 ≤ v) (hi : v < 2147483648) : sint32 v = v := by
  rw [cm_sint32_eq]; omega

theorem cm_copyDistance_succ (d : Nat) : ∀ (k : Nat) (o : List Nat),
    ZlibFormat.copyDistance (k + 1) d o = (ZlibFormat.copyDistance k d o).bind
      (fun r => if 0 < d ∧ d ≤ r.length then some (r ++ [r.getD (r.length - d) 0]) else none)
  | 0, o => by
    simp only [ZlibFormat.copyDistance, Option.bind_eq_bind, Option.bind_some]
    by_cases g : 0 < d ∧ d ≤ o.length <;> simp [g, guard]
  | k + 1, o => by
    rw [ZlibFormat.copyDistance]
    conv => rhs; rw [ZlibFormat.copyDistance]
    simp only [Option.bind_eq_bind]
    by_cases g : 0 < d ∧ d ≤ o.length
    · simp only [guard, if_pos g, Option.pure_def, Option.bind_some]
      exact cm_copyDistance_succ d k _
    · simp only [guard, if_neg g]; rfl

theorem cm_cell_setCell (acc : List Int) (a b v : Int) :
    cell (setCell acc a v) b = if a.toNat = b.toNat ∧ a.toNat < acc.length then v else cell acc b := by
  simp only [cell, setCell, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : a.toNat = b.toNat
  · rw [h]
    by_cases h2 : b.toNat < acc.length
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem cm_invariant {contents : List Int} {destBase offs length : Int} {out : List Int}
    (baseNonneg : 0 ≤ destBase) (fits : destBase + out.length + length ≤ contents.length)
    (offsLow : 1 ≤ offs) (offsHigh : offs ≤ out.length) (offsWindow : offs ≤ 32768)
    (lengthHigh : length < 2147483648)
    (held : slice contents destBase out.length = out) (bytes : ByteString out) :
    ∀ k : Nat, (k : Int) ≤ length →
      ∃ r, ZlibFormat.copyDistance k offs.toNat (out.map Int.toNat) = some r ∧
        r.length = out.length + k ∧ (∀ v ∈ r, v < 256) ∧
        ((List.range k).foldl
          (fun acc (i : Nat) =>
            setCell acc (destBase + out.length + i)
              (BV.norm 8 (cell acc (destBase + out.length +
                sint32 (BV.binaryTotal 32 .sub (i : Int) offs))))) contents).length =
            contents.length ∧
        (∀ j : Nat, j < r.length →
          cell ((List.range k).foldl
            (fun acc (i : Nat) =>
              setCell acc (destBase + out.length + i)
                (BV.norm 8 (cell acc (destBase + out.length +
                  sint32 (BV.binaryTotal 32 .sub (i : Int) offs))))) contents)
            (destBase + j) = (r.getD j 0 : Int)) ∧
        (∀ address : Int, ¬ (destBase + out.length ≤ address ∧ address < destBase + out.length + k) →
          cell ((List.range k).foldl
            (fun acc (i : Nat) =>
              setCell acc (destBase + out.length + i)
                (BV.norm 8 (cell acc (destBase + out.length +
                  sint32 (BV.binaryTotal 32 .sub (i : Int) offs))))) contents) address =
            cell contents address)
  | 0, _ => by
    refine ⟨out.map Int.toNat, rfl, by simp, ?_, rfl, ?_, fun _ _ => rfl⟩
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have := bytes w hw
      omega
    · intro j hj
      simp only [List.length_map] at hj
      simp only [List.range_zero, List.foldl_nil]
      have hj' : j < (slice contents destBase out.length).length := by rw [held]; exact hj
      have e1 : cell contents (destBase + j) = (slice contents destBase out.length)[j] := by
        simp only [slice, cell, List.getElem_take, List.getElem_drop]
        rw [List.getD_eq_getElem?_getD]
        have : (destBase + j).toNat = destBase.toNat + j := by omega
        rw [this, List.getElem?_eq_getElem]
        rfl
      rw [e1]
      simp only [held]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
      have := bytes _ (List.getElem_mem hj)
      simp
      omega
  | k + 1, hk => by
    obtain ⟨r, hr, rlen, rbytes, alen, acells, aframe⟩ := cm_invariant baseNonneg fits offsLow
      offsHigh offsWindow lengthHigh held bytes k (by omega)
    have g : 0 < offs.toNat ∧ offs.toNat ≤ r.length := by omega
    refine ⟨r ++ [r.getD (r.length - offs.toNat) 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cm_copyDistance_succ, hr]
      simp only [Option.bind_some, if_pos g]
    · simp [rlen]; omega
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact rbytes v hv
      · simp only [List.mem_singleton] at hv
        rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact rbytes _ (List.getElem_mem _)
    all_goals rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    all_goals rw [cm_sub32 (by omega) (by omega) offsLow offsWindow]
    · simp only [setCell, List.length_set]; exact alen
    · intro j hj
      rw [cm_cell_setCell]
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hjr : j = r.length
      · subst hjr
        rw [if_pos (by constructor <;> omega)]
        have idx : destBase + ↑out.length + (↑k - offs) =
            destBase + ((r.length - offs.toNat : Nat) : Int) := by omega
        rw [idx, acells _ (by omega)]
        have rb := rbytes (r.getD (r.length - offs.toNat) 0) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _)
        rw [cm_norm_of_range (by omega) (by have e : (2:Int)^8 = 256 := rfl; rw [e]; omega)]
        rw [List.getD_eq_getElem?_getD (l := r ++ _), List.getElem?_append_right (by omega)]
        simp
      · rw [if_neg (by omega), acells j (by omega)]
        rw [List.getD_eq_getElem?_getD (l := r ++ _), List.getElem?_append_left (by omega),
          List.getD_eq_getElem?_getD]
    · intro address hout
      rw [cm_cell_setCell, if_neg (by omega), aframe address (by omega)]

theorem copyMatch_format {contents : List Int} {destBase offs length : Int} {out : List Int}
    {outF : List Nat}
    (baseNonneg : 0 ≤ destBase) (fits : destBase + out.length + length ≤ contents.length)
    (offsLow : 1 ≤ offs) (offsHigh : offs ≤ out.length) (offsWindow : offs ≤ 32768)
    (lengthLow : 0 ≤ length)
    (lengthHigh : length < 2147483648)
    (held : slice contents destBase out.length = out) (bytes : ByteString out)
    (copied : ZlibFormat.copyDistance length.toNat offs.toNat (out.map Int.toNat) = some outF) :
    let final := copyMatchM contents (destBase + out.length) offs length
    outF.length = out.length + length.toNat ∧ slice final destBase outF.length = outF.map Int.ofNat ∧
      ByteString (outF.map Int.ofNat) ∧ final.length = contents.length ∧
      ∀ address : Int, ¬ (destBase + out.length ≤ address ∧ address < destBase + out.length + length) →
        cell final address = cell contents address := by
  intro final
  obtain ⟨r, hr, rlen, rbytes, alen, acells, aframe⟩ := cm_invariant baseNonneg fits offsLow
    offsHigh offsWindow lengthHigh held bytes length.toNat (by omega)
  rw [copied] at hr
  cases hr
  have hfinal : final = (List.range length.toNat).foldl
      (fun acc (i : Nat) =>
        setCell acc (destBase + out.length + i)
          (BV.norm 8 (cell acc (destBase + out.length +
            sint32 (BV.binaryTotal 32 .sub (i : Int) offs))))) contents := by
    simp only [final, copyMatchM, cm_sint32_small lengthLow lengthHigh]
  rw [hfinal]
  generalize (List.range length.toNat).foldl _ contents = F at alen acells aframe ⊢
  refine ⟨rlen, ?_, ?_, alen, ?_⟩
  · apply List.ext_getElem
    · simp only [slice, List.length_take, List.length_drop, List.length_map, alen]
      omega
    · intro j h1 h2
      simp only [List.length_map] at h2
      have e := acells j h2
      simp only [cell] at e
      simp only [slice, List.getElem_take, List.getElem_drop, List.getElem_map]
      have : (destBase + j).toNat = destBase.toNat + j := by omega
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        rw [alen]; omega)] at e
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at e
      simpa using e
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have := rbytes w hw
    constructor <;> simp <;> omega
  · intro address h
    exact aframe address (by omega)

end Meaning_CopyMatchFormat_
export Meaning_CopyMatchFormat_ (copyMatch_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_GetbitsBaseMReader_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem relEqZero {num : Int} (low : 0 ≤ num) (high : num ≤ 25) :
    BV.relation 32 .eq num 0 = decide (num = 0) := by
  bv_omega

theorem getbitsBaseM_reader {srcBase : Int} {src contents : List Int} {h : Hdr} {pos : Nat}
    {num base : Int}
    (reader : ReaderAt srcBase src h pos) (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (low : 0 ≤ num) (high : num ≤ 25) :
    (getbitsBaseM contents h num base).1 = BV.binaryTotal 32 .add base (vbitsVal src pos num.toNat) ∧
      ReaderAt srcBase src (getbitsBaseM contents h num base).2 (pos + num.toNat) ∧
      (getbitsBaseM contents h num base).2.destStart = h.destStart ∧
      (getbitsBaseM contents h num base).2.dest = h.dest ∧
      (getbitsBaseM contents h num base).2.destEnd = h.destEnd := by
  by_cases hz : num = 0
  · subst hz
    simp [getbitsBaseM, relEqZero, vbitsVal, reader]
  · obtain ⟨h1, h2, h3, h4, h5⟩ :=
      getbitsM_reader (contents := contents) reader bytes source srcNonneg low high
    simp only [getbitsBaseM, relEqZero low high, hz, decide_false, Bool.false_eq_true, if_false]
    exact ⟨by rw [h1], h2, h3, h4, h5⟩

end Meaning_GetbitsBaseMReader_
export Meaning_GetbitsBaseMReader_ (getbitsBaseM_reader)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ReadBits_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem sum_map_two_mul (g : Nat → Nat) (l : List Nat) :
    (l.map fun i => 2 * g i).sum = 2 * (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem vbitsVal_succ (src : List Int) (pos n : Nat) :
    vbitsVal src pos (n + 1) = vbit src pos + 2 * vbitsVal src (pos + 1) n := by
  unfold vbitsVal
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  congr 1
  rw [← sum_map_two_mul]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.pow_succ]
  rw [show pos + (i + 1) = pos + 1 + i by omega, Nat.mul_comm (2 ^ i) 2, Nat.mul_left_comm]

/-- `readBits_vbits` without the length claim in the case `n = 0`, where it fails. -/
theorem readBits_vbits_aux {src : List Int} {bits : List Nat} {pos n v : Nat}
    {r : ZlibFormat.Reader}
    (agree : BitsAgree src bits)
    (read : ZlibFormat.Reader.readBits n ⟨bits, pos⟩ = some (v, r)) :
    r = ⟨bits, pos + n⟩ ∧ v = vbitsVal src pos n ∧ (n = 0 ∨ pos + n ≤ bits.length) := by
  induction n generalizing pos v r with
  | zero =>
    simp [ZlibFormat.Reader.readBits] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨rfl, by simp [vbitsVal], Or.inl rfl⟩
  | succ n ih =>
    simp only [ZlibFormat.Reader.readBits, ZlibFormat.Reader.readBit] at read
    cases hb : bits[pos]? with
    | none => simp [hb] at read
    | some b =>
      have hpos : pos < bits.length := by
        rcases List.getElem?_eq_some_iff.mp hb with ⟨h, _⟩; exact h
      have hbv : b = vbit src pos := by
        rw [← agree.2 pos hpos]
        simp [List.getD, hb]
      by_cases hle : b ≤ 1
      · cases hr : ZlibFormat.Reader.readBits n ⟨bits, pos + 1⟩ with
        | none => simp [hb, hr, guard, hle] at read
        | some p =>
          obtain ⟨high, final⟩ := p
          obtain ⟨h1, h2, h3⟩ := ih hr
          simp [hb, hr, guard, hle] at read
          obtain ⟨rfl, rfl⟩ := read
          refine ⟨by rw [h1]; simp only [Nat.add_assoc, Nat.add_comm 1 n], ?_, Or.inr ?_⟩
          · rw [vbitsVal_succ, hbv, h2]
          · rcases h3 with h3 | h3
            · subst h3; omega
            · omega
      · simp [hb, guard, hle, failure] at read

theorem readBits_vbits {src : List Int} {bits : List Nat} {pos n v : Nat} {r : ZlibFormat.Reader}
    (agree : BitsAgree src bits)
    (read : ZlibFormat.Reader.readBits n ⟨bits, pos⟩ = some (v, r)) :
    r = ⟨bits, pos + n⟩ ∧ v = vbitsVal src pos n ∧ (n = 0 ∨ pos + n ≤ bits.length) :=
  readBits_vbits_aux agree read

end Meaning_ReadBits_
export Meaning_ReadBits_ (readBits_vbits)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockStepMatch_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib
open LHL.Task.TinfP.Support

theorem norm32_eq (x : Int) : BV.norm 32 x = x % 4294967296 := by
  bv_omega

theorem add32_eq (a b : Int) : BV.binaryTotal 32 .add a b = (a + b) % 4294967296 := by
  bv_omega

theorem sub32_eq (a b : Int) : BV.binaryTotal 32 .sub a b = (a - b) % 4294967296 := by
  bv_omega

theorem slt32_eq (a b : Int) : BV.relation 32 .slt a b = decide (sint32 a < sint32 b) := by
  bv_omega

theorem eq32_eq (a b : Int) :
    BV.relation 32 .eq a b = decide (a % 4294967296 = b % 4294967296) := by
  bv_omega

theorem optGuard (p : Prop) [Decidable p] :
    (guard p : Option Unit) = if p then some () else none := rfl

theorem readBits_lt : ∀ (n : Nat) (r r' : ZlibFormat.Reader) (v : Nat),
    ZlibFormat.Reader.readBits n r = some (v, r') → v < 2 ^ n
  | 0, r, r', v, h => by
    simp only [ZlibFormat.Reader.readBits, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | n + 1, r, r', v, h => by
    simp only [ZlibFormat.Reader.readBits, ZlibFormat.Reader.readBit, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨b, nx⟩, hb, ⟨hi, fi⟩, hrest, hv⟩ := h
    obtain ⟨a, _, u, hg, hab⟩ := hb
    simp only [Prod.mk.injEq] at hab hv
    obtain ⟨rfl, rfl⟩ := hab
    have hle : a ≤ 1 := by
      by_cases hc : a ≤ 1
      · exact hc
      · simp [hc, optGuard] at hg
    have := readBits_lt n _ _ _ hrest
    rw [Nat.pow_succ]
    omega

theorem copyDistance_length : ∀ (k d : Nat) (o c : List Nat),
    ZlibFormat.copyDistance k d o = some c → c.length = o.length + k
  | 0, d, o, c, h => by
    simp only [ZlibFormat.copyDistance, Option.some.injEq] at h
    subst h; rfl
  | k + 1, d, o, c, h => by
    simp only [ZlibFormat.copyDistance, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    rw [copyDistance_length k d _ c h, List.length_append, List.length_singleton]
    omega

theorem copyDistance_dist {k d : Nat} {o c : List Nat}
    (h : ZlibFormat.copyDistance (k + 1) d o = some c) : 0 < d ∧ d ≤ o.length := by
  simp only [ZlibFormat.copyDistance, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg, _⟩ := h
  by_cases hc : 0 < d ∧ d ≤ o.length
  · exact hc
  · simp [hc, optGuard] at hg

theorem tables_length : ∀ s, s < 29 →
    StaticMemory.lengthBits.getD s 0 = (ZlibFormat.lengthExtra.getD s 0 : Int) ∧
    StaticMemory.lengthBase.getD s 0 = (ZlibFormat.lengthBase.getD s 0 : Int) ∧
    ZlibFormat.lengthExtra.getD s 0 ≤ 5 ∧ 3 ≤ ZlibFormat.lengthBase.getD s 0 ∧
    ZlibFormat.lengthBase.getD s 0 + 2 ^ ZlibFormat.lengthExtra.getD s 0 ≤ 259 := by
  decide

theorem tables_dist : ∀ s, s < 30 →
    StaticMemory.distBits.getD s 0 = (ZlibFormat.distanceExtra.getD s 0 : Int) ∧
    StaticMemory.distBase.getD s 0 = (ZlibFormat.distanceBase.getD s 0 : Int) ∧
    ZlibFormat.distanceExtra.getD s 0 ≤ 13 ∧
    ZlibFormat.distanceBase.getD s 0 + 2 ^ ZlibFormat.distanceExtra.getD s 0 ≤ 32769 := by
  decide

theorem cond_ov : BV.relation 32 .eq (BV.norm 32 0) 0 = true := by
  rw [norm32_eq, eq32_eq]; decide

theorem cond_lit {sym : Nat} (lo : 257 ≤ sym) (hi : sym ≤ 285) :
    BV.relation 32 .slt (sym : Int) 256 = false ∧ BV.relation 32 .eq (sym : Int) 256 = false ∧
      BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub (sym : Int) 257) = false ∧
      (sint32 (BV.binaryTotal 32 .sub (sym : Int) 257)).toNat = sym - 257 := by
  simp only [slt32_eq, eq32_eq, sint32, norm32_eq, sub32_eq, decide_eq_false_iff_not]
  omega

theorem cond_max {m : Int} {s : Nat} (le : (s : Int) ≤ sint32 m) :
    BV.relation 32 .slt (BV.norm 32 m) (s : Int) = false := by
  simp only [sint32, norm32_eq] at le
  simp only [slt32_eq, sint32, norm32_eq, decide_eq_false_iff_not]
  omega

theorem cond_ne {m : Int} (ne : sint32 m ≠ -1) :
    BV.relation 32 .eq (BV.norm 32 m) (BV.norm 32 (-1)) = false := by
  simp only [sint32, norm32_eq] at ne
  simp only [eq32_eq, norm32_eq, decide_eq_false_iff_not]
  omega

theorem cond_dist {ds : Nat} (hi : ds < 30) :
    BV.relation 32 .slt 29 (ds : Int) = false ∧ (sint32 (ds : Int)).toNat = ds := by
  simp only [slt32_eq, sint32, norm32_eq, decide_eq_false_iff_not]
  omega

theorem sint32_small {n : Nat} (hi : n < 2147483648) : sint32 (n : Int) = n := by
  simp only [sint32, norm32_eq]
  omega

theorem slice_congr {a b : List Int} {base : Int} {len : Nat} (nb : 0 ≤ base)
    (la : base + len ≤ a.length) (lb : base + len ≤ b.length)
    (same : ∀ x, base ≤ x → x < base + len → cell a x = cell b x) :
    slice a base len = slice b base len := by
  unfold slice
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    have hs := same (base + i) (by omega) (by simp only [List.length_take] at h1; omega)
    unfold cell at hs
    have e : (base + (i : Int)).toNat = base.toNat + i := by omega
    rw [e] at hs
    simp only [List.length_take, List.length_drop] at h1 h2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show base.toNat + i < a.length by omega), List.getElem?_eq_getElem (show base.toNat + i < b.length by omega), Option.getD_some] at hs
    exact hs

theorem blockStepMatch_format {e : InflateEnv} {lt dt : Huff} {Llit Ldist bits : List Nat}
    {contents : List Int} {step : BlockStep} {pos : Nat} {out : List Int} {fuel : Nat}
    {outF : List Nat} {rF : ZlibFormat.Reader} {sym : Nat} {next : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (trees : BlockTrees lt dt Llit Ldist) (agree : BitsAgree e.src bits)
    (stepped : blockStepM lt dt e.d contents = some step)
    (decoded : ZlibFormat.decodeSymbol Llit ⟨bits, pos⟩ = some (sym, next)) (isMatch : 257 ≤ sym)
    (format : ZlibFormat.decodeCompressed Llit Ldist (fuel + 1) ⟨bits, pos⟩ (out.map Int.toNat) =
      some (outF, rF)) :
    StepAgrees e Llit Ldist bits fuel outF rF step := by
  rw [ZlibFormat.decodeCompressed, decoded] at format
  simp only [Option.bind_eq_bind, Option.bind_some] at format
  rw [if_neg (by omega), if_neg (by omega)] at format
  have hsym : sym ≤ 285 := by
    by_cases h : sym ≤ 285
    · exact h
    · simp [h, optGuard] at format
  simp only [hsym, optGuard, if_true, Option.bind_some] at format
  cases hRL : ZlibFormat.Reader.readBits (ZlibFormat.lengthExtra.getD (sym - 257) 0) next with
  | none => simp only [hRL, Option.bind_none, reduceCtorEq] at format
  | some pL =>
  obtain ⟨lo, aL⟩ := pL
  cases hDS : ZlibFormat.decodeSymbol Ldist aL with
  | none => simp only [hRL, hDS, Option.bind_some, Option.bind_none, reduceCtorEq] at format
  | some pD =>
  obtain ⟨ds, aS⟩ := pD
  have hds : ds < 30 := by
    by_cases h : ds < 30
    · exact h
    · simp only [hRL, hDS, h, Option.bind_some, Option.bind_none, if_false, reduceCtorEq] at format
  cases hRD : ZlibFormat.Reader.readBits (ZlibFormat.distanceExtra.getD ds 0) aS with
  | none => simp only [hRL, hDS, hds, hRD, Option.bind_some, Option.bind_none, if_true,
      reduceCtorEq] at format
  | some pO =>
  obtain ⟨dO, fin⟩ := pO
  cases hCP : ZlibFormat.copyDistance (ZlibFormat.lengthBase.getD (sym - 257) 0 + lo)
      (ZlibFormat.distanceBase.getD ds 0 + dO) (List.map Int.toNat out) with
  | none => simp only [hRL, hDS, hds, hRD, hCP, Option.bind_some, Option.bind_none, if_true,
      reduceCtorEq] at format
  | some copied =>
  simp only [hRL, hDS, hds, hRD, hCP, Option.bind_some, if_true] at format
  obtain ⟨srcBytes, capLo, capHi, ffSrc, srcBelow, ffDest, destBelow, disj, dFits, srcSlice,
    _, hdrStart⟩ := env
  obtain ⟨hR0, outBytes, hDest0, held⟩ := tracks
  obtain ⟨shL, okL, smallL, sizeL, maxL, shD, okD, smallD, sizeD, maxD, dtNe⟩ := trees
  obtain ⟨lenEq, ⟨_, _, dsEq, deEq, _, sane⟩, frame⟩ := framed
  have ff : StaticMemory.firstFree = 140 := by decide
  have dsize : Data.size = 618 := by decide
  rw [hdrStart] at dsEq deEq frame
  simp only at dsEq deEq frame
  obtain ⟨_, _, _, _, hdle⟩ := sane
  have srcNonneg : 0 ≤ e.srcBase := by omega
  have hsrc : slice contents e.srcBase e.src.length = e.src := by
    conv => rhs; rw [← srcSlice]
    refine slice_congr (a := contents) (b := e.start) srcNonneg (by omega) (by omega) ?_
    intro x lo hi
    apply frame x (by omega) (by omega)
    unfold Disjoint at disj
    omega
  -- the length symbol
  obtain ⟨h1, hdec1, hR1, hnext, _, hLsym, hov1, hds1, hd1, hde1⟩ :=
    decodeSym_format hR0 srcBytes hsrc srcNonneg agree shL okL smallL sizeL decoded
  have hmaxL := maxL sym hsym hLsym
  obtain ⟨tlb, tlB, tlbLe, tlBLo, tlBHi⟩ := tables_length (sym - 257) (by omega)
  rw [hnext] at hRL
  obtain ⟨hAL, hlo, _⟩ := readBits_vbits agree hRL
  have hloLt := readBits_lt _ _ _ _ hRL
  rcases hg2 : getbitsBaseM contents h1 (StaticMemory.lengthBits.getD (sym - 257) 0)
    (StaticMemory.lengthBase.getD (sym - 257) 0) with ⟨len, h2⟩
  obtain ⟨hlen, hR2, hds2, hd2, hde2⟩ :=
    getbitsBaseM_reader (contents := contents) (num := StaticMemory.lengthBits.getD (sym - 257) 0)
      (base := StaticMemory.lengthBase.getD (sym - 257) 0)
      hR1 srcBytes hsrc srcNonneg (by rw [tlb]; omega) (by rw [tlb]; omega)
  rw [hg2] at hlen hR2 hds2 hd2 hde2
  simp only at hlen hR2 hds2 hd2 hde2
  rw [tlb, tlB, Int.toNat_natCast, ← hlo, add32_eq] at hlen
  rw [tlb, Int.toNat_natCast] at hR2
  have hlen' : len = ((ZlibFormat.lengthBase.getD (sym - 257) 0 + lo : Nat) : Int) := by
    rw [hlen]; omega
  -- the distance symbol
  rw [hAL] at hDS
  obtain ⟨h3, hdec3, hR3, hnext3, _, hDsym, _, hds3, hd3, hde3⟩ :=
    decodeSym_format hR2 srcBytes hsrc srcNonneg agree shD okD smallD sizeD hDS
  have hmaxD := maxD ds hds hDsym
  obtain ⟨tdb, tdB, tdbLe, tdBHi⟩ := tables_dist ds hds
  rw [hnext3] at hRD
  obtain ⟨hFin, hdO, _⟩ := readBits_vbits agree hRD
  have hdOLt := readBits_lt _ _ _ _ hRD
  rcases hg4 : getbitsBaseM contents h3 (StaticMemory.distBits.getD ds 0)
    (StaticMemory.distBase.getD ds 0) with ⟨offs, h4⟩
  obtain ⟨hoffs, hR4, hds4, hd4, hde4⟩ :=
    getbitsBaseM_reader (contents := contents) (num := StaticMemory.distBits.getD ds 0)
      (base := StaticMemory.distBase.getD ds 0)
      hR3 srcBytes hsrc srcNonneg (by rw [tdb]; omega) (by rw [tdb]; omega)
  rw [hg4] at hoffs hR4 hds4 hd4 hde4
  simp only at hoffs hR4 hds4 hd4 hde4
  rw [tdb, tdB, Int.toNat_natCast, ← hdO, add32_eq] at hoffs
  rw [tdb, Int.toNat_natCast] at hR4
  have hoffs' : offs = ((ZlibFormat.distanceBase.getD ds 0 + dO : Nat) : Int) := by
    rw [hoffs]; omega
  -- the copy
  have hcopyLen := copyDistance_length _ _ _ _ hCP
  have hdist := copyDistance_dist (k := ZlibFormat.lengthBase.getD (sym - 257) 0 + lo - 1)
    (by rw [show ZlibFormat.lengthBase.getD (sym - 257) 0 + lo - 1 + 1 =
      ZlibFormat.lengthBase.getD (sym - 257) 0 + lo by omega]; exact hCP)
  simp only [List.length_map] at hcopyLen hdist
  have hpre := (format_prefix.1 _ _ _ _ _ _ _ format).1
  have hpreLen := hpre.length_le
  -- the pass
  obtain ⟨c2, c3, c5, hs⟩ := cond_lit isMatch hsym
  obtain ⟨c8, hsd⟩ := cond_dist hds
  have hsl : sint32 len = len := by rw [hlen']; exact sint32_small (by omega)
  have hso : sint32 offs = offs := by rw [hoffs']; exact sint32_small (by omega)
  rw [blockStepM, hdec1] at stepped
  split at stepped
  · rename_i heq0
    cases heq0
  rename_i _ s0 hh0 heq0
  obtain ⟨hs0, hhh0⟩ := Prod.mk.inj (Option.some.inj heq0)
  subst hs0 hhh0
  have nf : ¬ (false = true) := Bool.false_ne_true
  rw [hov1, cond_ov, Bool.not_true, if_neg nf, c2, if_neg nf, c3, if_neg nf, cond_max hmaxL, c5,
    cond_ne dtNe, Bool.false_or, Bool.false_or, if_neg nf, hs] at stepped
  dsimp -beta -iota -proj only at stepped
  split at stepped
  rename_i len0 h20 heq2
  rw [hg2] at heq2
  obtain ⟨hl0, hh20⟩ := Prod.mk.inj heq2
  subst hl0 hh20
  rw [hdec3] at stepped
  split at stepped
  · rename_i heq0
    cases heq0
  rename_i _ s3 hh3 heq3
  obtain ⟨hs3, hhh3⟩ := Prod.mk.inj (Option.some.inj heq3)
  subst hs3 hhh3
  rw [cond_max hmaxD, c8, Bool.false_or, if_neg nf, hsd] at stepped
  split at stepped
  rename_i offs0 h40 heq4
  rw [hg4] at heq4
  obtain ⟨ho0, hh40⟩ := Prod.mk.inj heq4
  subst ho0 hh40
  rw [hso, hsl] at stepped
  have e4d : h4.dest = e.destBase + out.length := by rw [hd4, hd3, hd2, hd1, hDest0]
  have e4s : h4.destStart = e.destBase := by rw [hds4, hds3, hds2, hds1, dsEq]
  have e4e : h4.destEnd = e.destBase + e.cap := by rw [hde4, hde3, hde2, hde1, deEq]
  rw [if_neg (by rw [e4d, e4s, hoffs']; omega)] at stepped
  by_cases room : h4.destEnd - h4.dest < len
  · rw [if_pos room] at stepped
    rw [Option.some.injEq] at stepped
    subst stepped
    unfold StepAgrees
    apply Or.inr
    refine ⟨rfl, ?_⟩
    rw [e4d, e4e, hlen'] at room
    omega
  · rw [if_neg room] at stepped
    rw [Option.some.injEq] at stepped
    subst stepped
    unfold StepAgrees
    rw [e4d, e4e, hlen'] at room
    have dNonneg : 0 ≤ e.d := by omega
    have copy := copyMatch_format (contents := contents) (destBase := e.destBase) (offs := offs)
      (length := len) (out := out) (outF := copied) (by omega) (by rw [hlen']; omega)
      (by rw [hoffs']; omega) (by rw [hoffs']; omega) (by rw [hoffs']; omega)
      (by rw [hlen']; omega) (by rw [hlen']; omega) held outBytes
      (by rw [hlen', hoffs', Int.toNat_natCast, Int.toNat_natCast]; exact hCP)
    simp only at copy
    obtain ⟨_, cslice, cbytes, clen, _⟩ := copy
    rw [← e4d] at cslice clen
    refine ⟨aS.pos + ZlibFormat.distanceExtra.getD ds 0, copied.map Int.ofNat, ⟨?_, cbytes, ?_, ?_⟩, ?_⟩
    · rw [hdrOf_putHdr dNonneg (by unfold hdrCells; omega)]
      exact hR4
    · rw [hdrOf_putHdr dNonneg (by unfold hdrCells; omega)]
      simp only [List.length_map]
      omega
    · unfold putHdr
      rw [slice_writeBlock_apart dNonneg (by simp [Hdr.cells]; omega) (by omega)
        (by simp only [List.length_map, Hdr.cells, List.length_cons, List.length_nil]
            unfold Disjoint; omega)]
      simpa only [List.length_map] using cslice
    · rw [List.map_map]
      have : (Int.toNat ∘ Int.ofNat) = id := by funext x; rfl
      rw [this, List.map_id, ← hFin]
      exact format

end Meaning_BlockStepMatch_
export Meaning_BlockStepMatch_ (blockStepMatch_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockStepFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem blockStep_format {e : InflateEnv} {lt dt : Huff} {Llit Ldist bits : List Nat}
    {contents : List Int} {step : BlockStep} {pos : Nat} {out : List Int} {fuel : Nat}
    {outF : List Nat} {rF : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (trees : BlockTrees lt dt Llit Ldist) (agree : BitsAgree e.src bits)
    (stepped : blockStepM lt dt e.d contents = some step)
    (format : ZlibFormat.decodeCompressed Llit Ldist (fuel + 1) ⟨bits, pos⟩ (out.map Int.toNat) =
      some (outF, rF)) :
    StepAgrees e Llit Ldist bits fuel outF rF step := by
  cases decoded : ZlibFormat.decodeSymbol Llit ⟨bits, pos⟩ with
  | none =>
    simp [ZlibFormat.decodeCompressed, decoded] at format
  | some p =>
    obtain ⟨sym, next⟩ := p
    by_cases h : sym ≤ 256
    · exact blockStepLiteral_format env framed tracks trees agree stepped decoded h format
    · exact blockStepMatch_format env framed tracks trees agree stepped decoded (by omega) format

end Meaning_BlockStepFormat_
export Meaning_BlockStepFormat_ (blockStep_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockRunFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem blockRun_format {e : InflateEnv} {lt dt : Huff} {Llit Ldist bits : List Nat}
    {contents final : List Int} {result : Int} {pos : Nat} {out : List Int} {fuel : Nat}
    {outF : List Nat} {rF : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (trees : BlockTrees lt dt Llit Ldist) (agree : BitsAgree e.src bits)
    (run : BlockRun lt dt e.d contents result final)
    (format : ZlibFormat.decodeCompressed Llit Ldist fuel ⟨bits, pos⟩ (out.map Int.toNat) =
      some (outF, rF)) :
    (result = TINF_OK ∧ Tracks e final rF.pos (outF.map Int.ofNat)) ∨
      (result = TINF_BUF_ERROR ∧ e.cap < outF.length) := by
  have envOk := env
  unfold EnvOk at envOk
  obtain ⟨_, cap0, _, ff, srcD, ffDest, destD, _, fitsStart, _, _, hdr0⟩ := envOk
  have ffNonneg : (0 : Int) ≤ StaticMemory.firstFree := by
    unfold StaticMemory.firstFree StaticMemory.distBaseAddr StaticMemory.distBitsAddr
      StaticMemory.lengthBaseAddr StaticMemory.lengthBitsAddr StaticMemory.clcidxAddr
    omega
  have sizeNonneg : (0 : Int) ≤ Data.size := by decide
  induction run generalizing pos out fuel with
  | @done contents result final stepped =>
      cases fuel with
      | zero => simp [ZlibFormat.decodeCompressed] at format
      | succ fuel =>
          exact blockStep_format env framed tracks trees agree stepped format
  | @next contents middle result final stepped _ ih =>
      cases fuel with
      | zero => simp [ZlibFormat.decodeCompressed] at format
      | succ fuel =>
          have agrees := blockStep_format env framed tracks trees agree stepped format
          obtain ⟨pos', out', tracks', format'⟩ := agrees
          have framed' := framed
          obtain ⟨len, ⟨_, _, ds, de, _, sane⟩, _⟩ := framed'
          rw [hdr0] at ds de
          simp only at ds de
          have fits : e.d + Data.size ≤ contents.length := by rw [len]; exact fitsStart
          have destIn : Valid contents (hdrOf contents e.d).destStart
              ((hdrOf contents e.d).destEnd - (hdrOf contents e.d).destStart) := by
            rw [ds, de]
            exact ⟨by omega, by omega, by omega⟩
          obtain ⟨adv, _, _⟩ := Facts.blockStepM_advance (by omega) fits sane destIn stepped
          simp only [BlockStep.contents] at adv
          exact ih (Support.advance_trans framed adv) tracks' format'

end Meaning_BlockRunFormat_
export Meaning_BlockRunFormat_ (blockRun_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_CountsMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_small {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < (2 ^ w : Nat)) :
    BV.norm w v = v := by
  bv_omega

theorem rel_sle {v : Nat} (h : v ≤ 15) : BV.relation 32 .sle (v : Int) 15 = true := by
  have key : ∀ w : Fin 16, BV.relation 32 .sle ((w.val : Nat) : Int) 15 = true := by decide
  exact key ⟨v, by omega⟩

theorem rel_eq {v : Nat} (h : v ≤ 15) :
    BV.relation 32 .eq (v : Int) 0 = decide (v = 0) := by
  have key : ∀ w : Fin 16, BV.relation 32 .eq ((w.val : Nat) : Int) 0 = decide (w.val = 0) := by
    decide
  exact key ⟨v, by omega⟩

theorem add16 {c : Nat} (h : c < 65535) :
    BV.binaryTotal 16 .add (BV.norm 16 (c : Int)) 1 = (c : Int) + 1 := by
  bv_omega

theorem countOf_take_succ (L : List Nat) (k l : Nat) (hk : k < L.length) :
    countOf (L.take (k + 1)) l = countOf (L.take k) l + (if L[k] = l then 1 else 0) := by
  unfold countOf
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append,
    List.length_append]
  by_cases h : L[k] = l
  · simp [h]
  · simp [h]

theorem countOf_le (L : List Nat) (l : Nat) : countOf L l ≤ L.length := by
  unfold countOf; exact List.length_filter_le _ _

theorem maxSymOf_take_succ (L : List Nat) (k : Nat) (hk : k < L.length) :
    maxSymOf (L.take (k + 1)) = if L[k] = 0 then maxSymOf (L.take k) else (k : Int) := by
  unfold maxSymOf
  have hl1 : (L.take (k + 1)).length = k + 1 := by simp; omega
  have hl0 : (L.take k).length = k := by simp; omega
  rw [hl1, hl0, List.range_succ, List.filter_append]
  have hc : (List.range k).filter (fun i => (L.take (k + 1)).getD i 0 != 0) =
      (List.range k).filter (fun i => (L.take k).getD i 0 != 0) := by
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    simp [List.getD_eq_getElem?_getD, hi, show i < k + 1 by omega]
  rw [hc]
  have hk' : (L.take (k + 1)).getD k 0 = L[k] := by
    simp [List.getD_eq_getElem?_getD, hk]
  split
  · simp [*]
  · simp [*]

def C (L : List Nat) (k : Nat) : List Int :=
  (List.range 16).map (fun l => if l = 0 then 0 else (countOf (L.take k) l : Int))

theorem countsM_prefix {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288) :
    ∀ k, k ≤ L.length →
      (List.range k).foldl (countStepM (L.map Int.ofNat))
          (some (List.replicate 16 0, BV.norm 32 (-1))) =
        some (C L k, BV.norm 32 (maxSymOf (L.take k))) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil, List.take_zero]
    refine congrArg some (Prod.ext ?_ rfl)
    simp [C, countOf]
    decide
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, countStepM]
    have hv : L[k] ≤ 15 := small _ (List.getElem_mem _)
    have hlen : lenAt (L.map Int.ofNat) k = (L[k] : Int) := by
      unfold lenAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]
      exact norm_small (by omega) (by simp; omega)
    rw [hlen, rel_sle hv, rel_eq hv]
    simp only [if_true]
    by_cases h0 : L[k] = 0
    · simp only [h0, decide_true, if_true]
      rw [maxSymOf_take_succ L k (by omega)]
      simp only [h0, if_true]
      refine congrArg some (Prod.ext ?_ rfl)
      simp only [C]
      apply List.map_congr_left
      intro l _
      by_cases hl : l = 0
      · simp [hl]
      · rw [countOf_take_succ L k l (by omega), h0]; simp [hl, Ne.symm hl]
    · simp only [h0, decide_false]
      rw [maxSymOf_take_succ L k (by omega)]
      simp only [h0, if_false]
      have hget : (C L k).getD (L[k] : Int).toNat 0 = (countOf (L.take k) L[k] : Int) := by
        simp [C, List.getD_eq_getElem?_getD, show L[k] < 16 by omega, h0]
      rw [hget]
      have hc : countOf (L.take k) L[k] < 65535 := by
        have := countOf_le (L.take k) L[k]; simp at this; omega
      rw [add16 hc]
      simp only [Bool.false_eq_true, if_false]
      refine congrArg some (Prod.ext ?_ rfl)
      apply List.ext_getElem
      · simp [C]
      · intro i h1 h2
        simp only [Int.toNat_natCast, List.getElem_set]
        simp only [C, List.getElem_map, List.getElem_range]
        rw [countOf_take_succ L k i (by omega)]
        split
        · subst_vars; simp [h0]
        · split
          · omega
          · simp

theorem countsM_spec {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288) :
    countsM (L.map Int.ofNat) L.length =
      some ((List.range 16).map (fun l => if l = 0 then 0 else (countOf L l : Int)),
        BV.norm 32 (maxSymOf L)) := by
  have := countsM_prefix small size L.length (Nat.le_refl _)
  simpa [C, countsM] using this

end Meaning_CountsMSpec_
export Meaning_CountsMSpec_ (countsM_spec)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FillMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_nat {w n : Nat} (h : n < 2 ^ w) : BV.norm w (n : Int) = n := by
  bv_omega

theorem add16 {a : Nat} (h : a + 1 < 65536) :
    BV.binaryTotal 16 .add (a : Int) 1 = ((a + 1 : Nat) : Int) := by
  bv_omega

theorem eq0_small : ∀ v : Nat, v < 16 → BV.relation 32 .eq (v : Int) 0 = (v == 0) := by
  decide

theorem filter_range_take (L : List Nat) (p : Nat → Bool) :
    ∀ n, n ≤ L.length →
      ((List.range n).filter (fun x => p (L.getD x 0))).length = ((L.take n).filter p).length
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.filter_append, List.length_append, filter_range_take L p n (by omega),
      List.take_add_one, List.filter_append, List.length_append]
    simp [List.filter_cons, List.getElem?_eq_getElem (show n < L.length by omega)]
    split <;> rfl

theorem countOf_take_succ (L : List Nat) (n l : Nat) (h : n < L.length) :
    countOf (L.take (n + 1)) l = countOf (L.take n) l + (if L.getD n 0 = l then 1 else 0) := by
  simp only [countOf, List.take_add_one, List.filter_append, List.length_append,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  by_cases e : L[n] = l <;> simp [e]

theorem symsOfLength_length (L : List Nat) (w : Nat) :
    (symsOfLength L w).length = countOf L w := by
  have := filter_range_take L (· == w) L.length (Nat.le_refl _)
  simp only [List.take_length] at this
  exact this

theorem syms_get (L : List Nat) (i w : Nat) (hi : i < L.length) (hw : L.getD i 0 = w) :
    (symsOfLength L w)[countOf (L.take i) w]? = some i := by
  have gen : ∀ n, i < n → n ≤ L.length →
      ((List.range n).filter (fun x => L.getD x 0 == w))[countOf (L.take i) w]? = some i := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h1 h2
      have len := filter_range_take L (· == w) i (by omega)
      rw [List.range_succ, List.filter_append]
      by_cases e : i = n
      · subst e
        rw [List.getElem?_append_right (by simp only [countOf] at *; omega)]
        simp [List.getD_eq_getElem?_getD] at hw
        simp [countOf, ← len, hw]
      · have lt : countOf (L.take i) w < ((List.range n).filter (fun x => L.getD x 0 == w)).length := by
          have := ih (by omega) (by omega)
          exact (List.getElem?_eq_some_iff.mp this).1
        rw [List.getElem?_append_left lt]
        exact ih (by omega) (by omega)
  exact gen L.length hi (Nat.le_refl _)

def off (L : List Nat) (l : Nat) : Nat :=
  ((List.range l).map fun j => if j = 0 then 0 else countOf L j).sum

def F (L : List Nat) (m : Nat) : List Nat :=
  (List.range m).flatMap fun l => symsOfLength L (l + 1)

theorem F_succ (L : List Nat) (m : Nat) : F L (m + 1) = F L m ++ symsOfLength L (m + 1) := by
  simp [F, List.range_succ, List.flatMap_append]

theorem off_succ (L : List Nat) (m : Nat) :
    off L (m + 1) = off L m + (if m = 0 then 0 else countOf L m) := by
  simp [off, List.range_succ]

theorem F_length (L : List Nat) (m : Nat) : (F L m).length = off L (m + 1) := by
  induction m with
  | zero => simp [F, off]
  | succ m ih => rw [F_succ, List.length_append, ih, symsOfLength_length, off_succ (m := m + 1)]; simp

theorem F_mem (L : List Nat) (m x : Nat) :
    x ∈ F L m ↔ x < L.length ∧ 1 ≤ L.getD x 0 ∧ L.getD x 0 ≤ m := by
  simp only [F, List.mem_flatMap, List.mem_range, symsOfLength, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, hx, e⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨L.getD x 0 - 1, by omega, h1, by omega⟩

theorem F_nodup (L : List Nat) (m : Nat) : (F L m).Nodup := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    rw [F_succ, List.nodup_append]
    refine ⟨ih, List.Nodup.sublist List.filter_sublist List.nodup_range, ?_⟩
    intro a ha b hb e
    subst e
    rw [F_mem] at ha
    simp only [symsOfLength, List.mem_filter, beq_iff_eq] at hb
    omega

theorem F_prefix (L : List Nat) (m j : Nat) (hj : j < (F L m).length) :
    ∀ d, (F L (m + d))[j]? = (F L m)[j]? ∧ (F L m).length ≤ (F L (m + d)).length := by
  intro d
  induction d with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ d ih =>
    rw [← Nat.add_assoc, F_succ, List.getElem?_append_left (by omega), List.length_append]
    exact ⟨ih.1, by omega⟩

theorem sorted_eq (L : List Nat) : sortedSyms L = F L 15 := rfl

def pos (L : List Nat) (i : Nat) : Nat :=
  off L (L.getD i 0) + countOf (L.take i) (L.getD i 0)

theorem key (L : List Nat) (i : Nat) (hi : i < L.length) (h0 : L.getD i 0 ≠ 0)
    (h15 : L.getD i 0 ≤ 15) : (sortedSyms L)[pos L i]? = some i := by
  have hF : (F L (L.getD i 0))[pos L i]? = some i := by
    have e : L.getD i 0 = (L.getD i 0 - 1) + 1 := by omega
    have lenF := F_length L (L.getD i 0 - 1)
    rw [← e] at lenF
    have sg := syms_get L i (L.getD i 0) hi rfl
    rw [e, F_succ, ← e, List.getElem?_append_right (by rw [lenF, pos]; omega), lenF]
    simpa [pos] using sg
  have lt : pos L i < (F L (L.getD i 0)).length := (List.getElem?_eq_some_iff.mp hF).1
  have := (F_prefix L (L.getD i 0) (pos L i) lt (15 - L.getD i 0)).1
  rw [show L.getD i 0 + (15 - L.getD i 0) = 15 by omega, hF] at this
  exact this

theorem nodup_inj {l : List Nat} (nd : l.Nodup) {a b x : Nat}
    (ha : l[a]? = some x) (hb : l[b]? = some x) : a = b := by
  rw [List.getElem?_eq_some_iff] at ha hb
  obtain ⟨ha, ea⟩ := ha
  obtain ⟨hb, eb⟩ := hb
  have pw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
  by_cases lt : a < b
  · exact absurd (ea.trans eb.symm) (pw a b ha hb lt)
  by_cases gt : b < a
  · exact absurd (eb.trans ea.symm) (pw b a hb ha gt)
  omega

theorem getD_small {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (x : Nat) : L.getD x 0 ≤ 15 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[x]? with
  | none => simp
  | some v => exact small v (List.mem_of_getElem? h)

theorem sorted_length {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) :
    (sortedSyms L).length = numCodes L := by
  have perm : (sortedSyms L).Perm ((List.range L.length).filter (fun x => L.getD x 0 != 0)) := by
    rw [sorted_eq, List.perm_ext_iff_of_nodup (F_nodup L 15) (List.Nodup.sublist List.filter_sublist List.nodup_range)]
    intro a
    have := getD_small small a
    rw [F_mem]
    simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
    omega
  rw [perm.length_eq, filter_range_take L (· != 0) L.length (Nat.le_refl _), List.take_length]
  rfl

theorem lenAt_eq {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (n : Nat) (h : n < L.length) :
    lenAt (L.map Int.ofNat) n = ((L.getD n 0 : Nat) : Int) := by
  have e : (L.map Int.ofNat).getD n 0 = ((L.getD n 0 : Nat) : Int) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  unfold lenAt
  rw [e]
  exact norm_nat (by have := getD_small small n; omega)

theorem pos_lt {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288)
    (i : Nat) (hi : i < L.length) (h0 : L.getD i 0 ≠ 0) : pos L i < 288 := by
  have := (List.getElem?_eq_some_iff.mp (key L i hi h0 (getD_small small i))).1
  rw [sorted_length small] at this
  have : numCodes L ≤ L.length := List.length_filter_le _ _
  omega

theorem fill_inv {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288)
    (offs symbols : List Int) (hol : offs.length = 16)
    (hov : ∀ l, l < 16 → offs.getD l 0 = (off L l : Int)) (hs : symbols.length = 288) :
    ∀ n, n ≤ L.length →
      let st := (List.range n).foldl (fillStepM (L.map Int.ofNat)) (offs, symbols)
      st.1.length = 16 ∧ st.2.length = 288 ∧
        (∀ l, 1 ≤ l → l < 16 → st.1.getD l 0 = ((off L l + countOf (L.take n) l : Nat) : Int)) ∧
        ∀ i, i < n → L.getD i 0 ≠ 0 → st.2[pos L i]? = some (i : Int) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨hol, hs, ?_, by intro i hi; omega⟩
    intro l _ hl
    simp only [List.range_zero, List.foldl_nil, List.take_zero, countOf, List.filter_nil,
      List.length_nil, Nat.add_zero]
    exact hov l hl
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fillStepM (L.map Int.ofNat)) (offs, symbols) (List.range n) = st at h1 h2 h3 h4
    have hv := getD_small small n
    simp only [fillStepM, lenAt_eq small n (by omega)]
    rw [eq0_small (L.getD n 0) (by omega)]
    by_cases z : L.getD n 0 = 0
    · rw [z]
      simp only [beq_self_eq_true, if_true]
      refine ⟨h1, h2, ?_, ?_⟩
      · intro l l1 l2
        rw [h3 l l1 l2, countOf_take_succ L n l (by omega), z]
        rw [if_neg (by omega)]
        rfl
      · intro i hi hi0
        have : i ≠ n := by intro e; subst e; exact hi0 z
        exact h4 i (by omega) hi0
    · have zb : (L.getD n 0 == 0) = false := by simpa using z
      simp only [zb, Bool.false_eq_true, if_false]
      have pl := pos_lt small size n (by omega) z
      have slotEq : st.1.getD (((L.getD n 0 : Nat) : Int)).toNat 0 = ((pos L n : Nat) : Int) := by
        rw [Int.toNat_natCast, h3 _ (by omega) (by omega)]; rfl
      rw [slotEq, norm_nat (show pos L n < 2 ^ 16 by omega), add16 (by omega), Int.toNat_natCast,
        Int.toNat_natCast, norm_nat (show n < 2 ^ 16 by omega)]
      refine ⟨by simp [h1], by simp [h2], ?_, ?_⟩
      · intro l l1 l2
        rw [countOf_take_succ L n l (by omega)]
        by_cases e : L.getD n 0 = l
        · subst e
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
          simp [pos]
          omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne e, ← List.getD_eq_getElem?_getD,
            h3 l l1 l2, if_neg e]
          simp
      · intro i hi hi0
        by_cases e : i = n
        · subst e
          rw [List.getElem?_set_self (by omega)]
        · have ne : pos L n ≠ pos L i := by
            intro pe
            have a := key L i (by omega) hi0 (getD_small small i)
            have b := key L n (by omega) z (getD_small small n)
            rw [pe, a] at b
            exact e (Option.some.inj b)
          rw [List.getElem?_set_ne ne]
          exact h4 i (by omega) hi0

theorem off_cast (L : List Nat) (l : Nat) :
    (((List.range l).map fun j => if j = 0 then 0 else countOf L j).sum : Int) = (off L l : Int) := rfl

theorem fillM_spec {L : List Nat} {symbols : List Int} (small : ∀ v ∈ L, v ≤ 15)
    (size : L.length ≤ 288) (sized : symbols.length = 288) :
    let offs := (List.range 16).map fun l =>
      (((List.range l).map fun j => if j = 0 then 0 else countOf L j).sum : Int)
    let filled := (fillM (L.map Int.ofNat) L.length offs symbols).2
    filled.length = 288 ∧
      ∀ j, j < numCodes L → BV.norm 16 (filled.getD j 0) = ((sortedSyms L).getD j 0 : Int) := by
  intro offs filled
  have hol : offs.length = 16 := by simp [offs]
  have hov : ∀ l, l < 16 → offs.getD l 0 = (off L l : Int) := by
    intro l hl
    simp only [offs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl,
      Option.map_some, Option.getD_some]
    exact off_cast L l
  obtain ⟨_, h2, _, h4⟩ := fill_inv small size offs symbols hol hov sized L.length (Nat.le_refl _)
  refine ⟨h2, ?_⟩
  intro j hj
  rw [← sorted_length small] at hj
  have hx : (sortedSyms L)[j]? = some (sortedSyms L)[j] := List.getElem?_eq_getElem hj
  have mem := (F_mem L 15 (sortedSyms L)[j]).mp (List.getElem_mem hj)
  have hk := key L _ mem.1 (by omega) (by omega)
  have pe := nodup_inj (F_nodup L 15) hk hx
  have hf := h4 _ mem.1 (by omega)
  rw [pe] at hf
  show BV.norm 16 (filled.getD j 0) = _
  rw [List.getD_eq_getElem?_getD, show filled[j]? = _ from hf, List.getD_eq_getElem?_getD, hx]
  simp only [Option.getD_some]
  exact norm_nat (by omega)

end Meaning_FillMSpec_
export Meaning_FillMSpec_ (fillM_spec)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_OffsetsMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_small {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) : BV.norm w x = x := by
  bv_omega

theorem ult_small {a b : Int} (ha : 0 ≤ a) (ha' : a < 2 ^ 32) (hb : 0 ≤ b) (hb' : b < 2 ^ 32) :
    BV.relation 32 .ult a b = decide (a < b) := by
  bv_omega

theorem eq_small {a b : Int} (ha : 0 ≤ a) (ha' : a < 2 ^ 32) (hb : 0 ≤ b) (hb' : b < 2 ^ 32) :
    BV.relation 32 .eq a b = decide (a = b) := by
  bv_omega

theorem sub_small {a b : Int} (hb : 0 ≤ b) (hab : b ≤ a) (ha' : a < 2 ^ 32) :
    BV.binaryTotal 32 .sub a b = a - b := by
  bv_omega
theorem mul_small {a : Int} (ha : 0 ≤ a) (ha' : 2 * a < 2 ^ 32) :
    BV.binaryTotal 32 .mul 2 a = 2 * a := by
  bv_omega
theorem add_small {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < 2 ^ 32) :
    BV.binaryTotal 32 .add a b = a + b := by
  bv_omega

def cnt (L : List Nat) (j : Nat) : Nat := if j = 0 then 0 else countOf L j
def sumC (L : List Nat) (n : Nat) : Nat := ((List.range n).map (cnt L)).sum

theorem countOf_cons (x : Nat) (L : List Nat) (j : Nat) :
    countOf (x :: L) j = countOf L j + if x = j then 1 else 0 := by
  unfold countOf; by_cases h : x = j <;> simp [h]

theorem numCodes_cons (x : Nat) (L : List Nat) :
    numCodes (x :: L) = numCodes L + if x = 0 then 0 else 1 := by
  unfold numCodes; by_cases h : x = 0 <;> simp [h]

theorem sumC_cons (x : Nat) (L : List Nat) (n : Nat) :
    sumC (x :: L) n = sumC L n + if x ≠ 0 ∧ x < n then 1 else 0 := by
  induction n with
  | zero => simp [sumC]
  | succ n ih =>
    simp only [sumC, List.range_succ, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, countOf_cons]
    by_cases h0 : n = 0
    · subst h0; by_cases hx : x = 0 <;> simp [hx]
    · simp only [h0, if_false]
      by_cases hx : x = n
      · subst hx; simp [h0]; omega
      · simp only [hx, if_false]
        by_cases h1 : x ≠ 0 ∧ x < n
        · have : x ≠ 0 ∧ x < n + 1 := ⟨h1.1, by omega⟩
          simp only [h1, this]; omega
        · have : ¬ (x ≠ 0 ∧ x < n + 1) := by omega
          simp only [h1, this]; simp

theorem sumC_nil (n : Nat) : sumC [] n = 0 := by
  induction n with
  | zero => simp [sumC]
  | succ n ih =>
    simp only [sumC, List.range_succ, List.map_append, List.sum_append] at ih ⊢
    simp [ih, cnt, countOf]

theorem sumC_le (L : List Nat) (n : Nat) : sumC L n ≤ L.length := by
  induction L with
  | nil => simp [sumC_nil]
  | cons x L ih => rw [sumC_cons]; simp; split <;> omega

theorem sumC_16 (L : List Nat) (small : ∀ v ∈ L, v ≤ 15) : sumC L 16 = numCodes L := by
  induction L with
  | nil => simp [sumC_nil, numCodes]
  | cons x L ih =>
    rw [sumC_cons, numCodes_cons, ih (fun v hv => small v (List.mem_cons_of_mem _ hv))]
    have := small x (List.mem_cons_self ..)
    by_cases hx : x = 0 <;> simp [hx] <;> omega

theorem cnt_le (L : List Nat) (j : Nat) : cnt L j ≤ L.length := by
  unfold cnt countOf; split
  · omega
  · exact List.length_filter_le _ _

theorem buildAvail_bound (L : List Nat) (n : Nat) (a : Int) (h : buildAvail L n = some a) :
    0 ≤ a ∧ a ≤ 2 ^ n := by
  induction n generalizing a with
  | zero => simp [buildAvail] at h; subst h; simp
  | succ n ih =>
    simp only [buildAvail] at h
    cases hb : buildAvail L n with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      have := ih b hb
      have := Int.natCast_nonneg (countOf L n)
      rw [Int.pow_succ]
      split at h <;> simp at h <;> omega

def offsN (counts : List Int) (n : Nat) : Option (Int × Int × List Int) :=
  (List.range n).foldl
    (fun acc i =>
      match acc with
      | none => none
      | some (available, numCodes, offs) =>
          let used := BV.norm 16 (counts.getD i 0)
          if BV.relation 32 .ult available used then none
          else
            some (BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub available used),
              BV.binaryTotal 32 .add numCodes used, offs.set i (BV.norm 16 numCodes)))
    (some (1, 0, List.replicate 16 0))

theorem offsetsM_eq (counts : List Int) : offsetsM counts = offsN counts 16 := rfl

theorem offsN_inv {L : List Nat} (size : L.length ≤ 288) (n : Nat) (hn : n ≤ 16) :
    let counts := (List.range 16).map (fun l => if l = 0 then 0 else (countOf L l : Int))
    (offsN counts n = none ↔ buildAvail L n = none) ∧
      ∀ a k offs, offsN counts n = some (a, k, offs) →
        buildAvail L n = some a ∧ k = (sumC L n : Int) ∧ offs.length = 16 ∧
        ∀ l, l < n → offs.getD l 0 = (sumC L l : Int) := by
  intro counts
  induction n with
  | zero => simp [offsN, buildAvail, sumC]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hstep : offsN counts (n + 1) = (fun acc i =>
      match acc with
      | none => none
      | some (available, numCodes, offs) =>
          let used := BV.norm 16 (counts.getD i 0)
          if BV.relation 32 .ult available used then none
          else
            some (BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub available used),
              BV.binaryTotal 32 .add numCodes used, offs.set i (BV.norm 16 numCodes)))
        (offsN counts n) n := by
      simp only [offsN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hc : counts.getD n 0 = (cnt L n : Int) := by
      simp only [counts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : n < 16), cnt]
      by_cases h : n = 0 <;> simp [h]
    have hcle := cnt_le L n
    have hsum : sumC L (n + 1) = sumC L n + cnt L n := by
      simp [sumC, List.range_succ]
    have hsle := sumC_le L (n + 1)
    cases hk : offsN counts n with
    | none =>
      have hb := ih1.mp hk
      rw [hstep, hk]
      simp [buildAvail, hb]
    | some st =>
      obtain ⟨a, k, offs⟩ := st
      obtain ⟨hb, hkk, hlen, hoffs⟩ := ih2 a k offs hk
      have ⟨ha0, ha1⟩ := buildAvail_bound L n a hb
      have h2n : (2 : Int) ^ n ≤ 2 ^ 15 := by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : n ≤ 15)
        exact_mod_cast this
      have hused : BV.norm 16 (counts.getD n 0) = (cnt L n : Int) := by
        rw [hc]; exact norm_small (by omega) (by omega)
      have hbA : buildAvail L (n + 1) =
          if a < (cnt L n : Int) then none else some (2 * (a - cnt L n)) := by
        simp only [buildAvail, hb, Option.bind_eq_bind, Option.bind_some, cnt]
        split <;> simp
      rw [hstep, hk, hbA]
      simp only [hused]
      rw [ult_small ha0 (by omega) (by omega) (by omega)]
      by_cases hlt : a < (cnt L n : Int)
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false, reduceCtorEq]
        refine ⟨by simp, ?_⟩
        intro a' k' offs' h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        rw [sub_small (by omega) (by omega) (by omega), mul_small (by omega) (by omega),
          hkk, add_small (by omega) (by omega) (by omega), norm_small (by omega) (by omega)]
        refine ⟨rfl, by rw [hsum]; push_cast; rfl, by simp [hlen], ?_⟩
        intro l hl
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
        by_cases hln : l = n
        · subst hln
          have : l < 16 := by omega
          simp [hlen, this]
        · simp only [Ne.symm hln, if_false]
          have := hoffs l (by omega)
          simpa [List.getD_eq_getElem?_getD] using this

theorem offsetsM_spec {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288) :
    let counts := (List.range 16).map (fun l => if l = 0 then 0 else (countOf L l : Int))
    (offsetsM counts = none ↔ buildAvail L 16 = none) ∧
      ∀ available codes offs, offsetsM counts = some (available, codes, offs) →
        buildAvail L 16 = some available ∧ codes = (numCodes L : Int) ∧ offs.length = 16 ∧
        (∀ l, l < 16 → offs.getD l 0 =
          (((List.range l).map fun j => if j = 0 then 0 else countOf L j).sum : Int)) ∧
        (buildCheckFails available codes counts = false ↔ BuildOk L) := by
  intro counts
  obtain ⟨h1, h2⟩ := offsN_inv size 16 (Nat.le_refl _)
  rw [offsetsM_eq]
  refine ⟨h1, ?_⟩
  intro a k offs h
  obtain ⟨hb, hk, hlen, hoffs⟩ := h2 a k offs h
  have hnc : k = (numCodes L : Int) := by rw [hk, sumC_16 L small]
  have ⟨ha0, ha1⟩ := buildAvail_bound L 16 a hb
  have hncle : numCodes L ≤ 288 := by have := sumC_le L 16; rw [sumC_16 L small] at this; omega
  refine ⟨hb, hnc, hlen, fun l hl => hoffs l hl, ?_⟩
  have hc1 : counts.getD 1 0 = (countOf L 1 : Int) := by
    simp [counts]
  have hc1le : countOf L 1 ≤ 288 := by have := cnt_le L 1; simp [cnt] at this; omega
  unfold buildCheckFails BuildOk
  rw [hc1, norm_small (by omega) (by omega), hnc,
    ult_small (by omega) (by omega) (by omega) (by omega),
    ult_small (by omega) (by omega) (by omega) (by omega),
    eq_small (by omega) (by omega) (by omega) (by omega),
    eq_small (by omega) (by omega) (by omega) (by omega)]
  constructor
  · intro hf
    refine ⟨a, hb, ?_, ?_⟩ <;> simp at hf <;> omega
  · rintro ⟨a', hb', hx, hy⟩
    rw [hb] at hb'
    simp only [Option.some.injEq] at hb'
    subst hb'
    simp; omega

end Meaning_OffsetsMSpec_
export Meaning_OffsetsMSpec_ (offsetsM_spec)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BuildTreeMShape_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem bt_norm_eqw (width : Nat) (value : Int) :
    BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem bt_rel_eq32 (a b : Int) :
    BV.relation 32 .eq a b = decide (a % 4294967296 = b % 4294967296) := by
  bv_omega

theorem bt_rel_ule32 (n : Nat) (h : n ≤ 288) :
    BV.relation 32 .ule (n : Int) 288 = true := by
  bv_omega

theorem bt_countOf_le (L : List Nat) (l : Nat) : countOf L l ≤ L.length :=
  List.length_filter_le _ _

theorem bt_numCodes_le (L : List Nat) : numCodes L ≤ L.length :=
  List.length_filter_le _ _

theorem bt_maxSymOf_range (L : List Nat) :
    -1 ≤ maxSymOf L ∧ maxSymOf L < L.length := by
  unfold maxSymOf
  cases hl : ((List.range L.length).filter fun i => L.getD i 0 != 0).getLast? with
  | none => simp; omega
  | some i =>
    have hm := List.mem_of_getLast? hl
    rw [List.mem_filter, List.mem_range] at hm
    simp; omega

theorem bt_sint32_norm (v : Int) (lo : -1 ≤ v) (hi : v < 2147483648) :
    sint32 (BV.norm 32 v) = v := by
  unfold sint32
  rw [bt_norm_eqw, bt_norm_eqw]
  have e : (2 : Int) ^ 32 = 4294967296 := rfl
  rw [e]
  omega

theorem buildTreeM_shape {L : List Nat} {t t' : Huff} {result : Int} (sized : t.WellSized)
    (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288)
    (built : buildTreeM t (L.map Int.ofNat) L.length = some (result, t')) :
    (result = TINF_OK ↔ BuildOk L) ∧
      (result = TINF_OK → TreeShape L t' ∧ t'.maxSymValue = maxSymOf L) := by
  have hok : TINF_DATA_ERROR ≠ TINF_OK := by decide
  unfold buildTreeM at built
  rw [bt_rel_ule32 _ size, if_pos rfl, Int.toNat_natCast, countsM_spec small size] at built
  have hoff := offsetsM_spec small size
  simp only at hoff
  obtain ⟨hnone, hsome⟩ := hoff
  revert built hnone hsome
  generalize hc : (List.range 16).map (fun l => if l = 0 then 0 else (countOf L l : Int)) = counts
  intro built hnone hsome
  simp only at built
  cases ho : offsetsM counts with
  | none =>
    rw [ho] at built
    simp only [Option.some.injEq, Prod.mk.injEq] at built
    obtain ⟨rfl, -⟩ := built
    have hb := hnone.mp ho
    refine ⟨⟨fun h => absurd h hok, fun ⟨a, ha, _⟩ => by rw [hb] at ha; cases ha⟩,
      fun h => absurd h hok⟩
  | some r =>
    obtain ⟨available, codes, offs⟩ := r
    obtain ⟨hav, hcodes, hlen, hoffs, hchk⟩ := hsome available codes offs ho
    rw [ho] at built
    simp only at built
    have hoffsEq : offs = (List.range 16).map fun l =>
        (((List.range l).map fun j => if j = 0 then 0 else countOf L j).sum : Int) := by
      apply List.ext_getElem (by simpa using hlen)
      intro i h1 h2
      have := hoffs i (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
      simp only [Option.getD_some] at this
      rw [this]; simp
    have hfill := fillM_spec (symbols := t.symbols) small size sized.2
    simp only at hfill
    rw [← hoffsEq] at hfill
    obtain ⟨-, hfilled⟩ := hfill
    have hcount : ∀ l, 1 ≤ l → l ≤ 15 → BV.norm 16 (counts.getD l 0) = (countOf L l : Int) := by
      intro l h1 h2
      have hb := bt_countOf_le L l
      rw [← hc, bt_norm_eqw]
      simp [List.getD_eq_getElem?_getD, show l < 16 by omega, show l ≠ 0 by omega]
      omega
    have hms := bt_maxSymOf_range L
    have hsint : sint32 (BV.norm 32 (maxSymOf L)) = maxSymOf L :=
      bt_sint32_norm _ hms.1 (by omega)
    have hnc := bt_numCodes_le L
    have hone : BV.relation 32 .eq codes 1 = decide (numCodes L = 1) := by
      rw [bt_rel_eq32, hcodes]
      by_cases h : numCodes L = 1
      · simp [h]
      · simp [h]; omega
    by_cases hf : buildCheckFails available codes counts = true
    · rw [if_pos hf] at built
      simp only [Option.some.injEq, Prod.mk.injEq] at built
      obtain ⟨rfl, -⟩ := built
      have hnb : ¬ BuildOk L := fun hb => by
        have := hchk.mpr hb; rw [hf] at this; cases this
      exact ⟨⟨fun h => absurd h hok, fun h => absurd h hnb⟩, fun h => absurd h hok⟩
    · rw [if_neg hf] at built
      have hb : BuildOk L := hchk.mp (by simpa using hf)
      rw [hone] at built
      by_cases h1 : numCodes L = 1
      · rw [if_pos (by simpa using h1)] at built
        simp only [Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨rfl, rfl⟩ := built
        refine ⟨⟨fun _ => hb, fun _ => rfl⟩, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
        · intro l hl1 hl2
          simp only [Huff.count, singleCodeM]
          by_cases hl : l = 1
          · subst hl
            have : (counts.set 1 2).getD 1 0 = 2 := by
              rw [← hc]; simp [List.getD_eq_getElem?_getD]
            rw [this]; simp [h1]; rfl
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
              ← List.getD_eq_getElem?_getD, hcount l hl1 hl2]
            simp [hl]
        · intro j hj
          simp only [Huff.symbol, singleCodeM]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hfilled j hj
        · simpa [Huff.maxSymValue, singleCodeM] using hsint
      · rw [if_neg (by simpa using h1)] at built
        simp only [Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨rfl, rfl⟩ := built
        refine ⟨⟨fun _ => hb, fun _ => rfl⟩, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
        · intro l hl1 hl2
          simp only [Huff.count]
          rw [hcount l hl1 hl2]
          simp [h1]
        · intro j hj
          exact hfilled j hj
        · simpa [Huff.maxSymValue] using hsint

end Meaning_BuildTreeMShape_
export Meaning_BuildTreeMShape_ (buildTreeM_shape)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ValidCodeLengths_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- The code space left after width `w`, unchecked: `remainingCodeSpace` and
`buildAvail` both compute it while it stays nonnegative. -/
def space (L : List Nat) : Nat → Int
  | 0 => 1
  | w + 1 => 2 * space L w - countOf L (w + 1)

theorem remaining_space (L : List Nat) :
    ∀ (fuel w s r : Nat), ZlibFormat.remainingCodeSpace L fuel (w + 1) s = some r →
      (s : Int) = space L w →
      (∀ k, w ≤ k → k ≤ w + fuel → 0 ≤ space L k) ∧ (r : Int) = space L (w + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro w s r h hs
      simp only [ZlibFormat.remainingCodeSpace, Option.some.injEq] at h
      subst h
      refine ⟨fun k h1 h2 => ?_, by simpa using hs⟩
      have : k = w := by omega
      subst this; rw [← hs]; omega
  | succ fuel ih =>
      intro w s r h hs
      simp only [ZlibFormat.remainingCodeSpace] at h
      split at h
      · rename_i hle
        have hsp : ((s * 2 - ZlibFormat.countLength L (w + 1) : Nat) : Int) = space L (w + 1) := by
          simp only [space]
          have : ZlibFormat.countLength L (w + 1) = countOf L (w + 1) := rfl
          rw [this] at hle ⊢
          omega
        obtain ⟨h1, h2⟩ := ih (w + 1) _ r h hsp
        refine ⟨fun k hk1 hk2 => ?_, by rw [h2]; congr 1; omega⟩
        rcases Nat.eq_or_lt_of_le hk1 with e | lt
        · subst e; rw [← hs]; omega
        · exact h1 k (by omega) (by omega)
      · simp at h

theorem buildAvail_space (L : List Nat) :
    ∀ l, (∀ k, k ≤ l → 0 ≤ space L k) → buildAvail L (l + 1) = some (2 * space L l) := by
  intro l
  induction l with
  | zero => intro _; simp [buildAvail, space]
  | succ l ih =>
      intro h
      have e := ih (fun k hk => h k (by omega))
      have h1 := h (l + 1) (Nat.le_refl _)
      simp only [space] at h1
      simp only [buildAvail] at e ⊢
      rw [e]
      simp only [Option.bind_eq_bind, Option.bind_some, Nat.add_one_ne_zero, if_false, space]
      rw [if_neg (by omega)]

theorem countOf_zero_of_gt {L : List Nat} {M k : Nat} (h : ∀ v ∈ L, v ≤ M)
    (hk : M < k) : countOf L k = 0 := by
  unfold countOf
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro v hv
  have := h v hv
  simp; omega

theorem space_above {L : List Nat} {M : Nat} (h : ∀ v ∈ L, v ≤ M) :
    ∀ d, space L (M + d) = 2 ^ d * space L M := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
      show 2 * space L (M + d) - countOf L (M + d + 1) = _
      rw [countOf_zero_of_gt h (by omega), ih, Int.pow_succ]
      rw [Int.natCast_zero, Int.sub_zero, ← Int.mul_assoc, Int.mul_comm 2 (2 ^ d)]

theorem countOf_le_numCodes (L : List Nat) {l : Nat} (hl : l ≠ 0) :
    countOf L l ≤ numCodes L := by
  unfold countOf numCodes
  induction L with
  | nil => simp
  | cons a t ih =>
      by_cases ha : a = l
      · subst ha; simp [hl]; omega
      · by_cases a0 : a = 0
        · subst a0; simp [ha]; omega
        · simp [ha, a0]; omega

theorem space_single {L : List Nat} (h : numCodes L = 1) : ∀ w, 1 ≤ space L w := by
  intro w
  induction w with
  | zero => simp [space]
  | succ w ih =>
      have := countOf_le_numCodes L (l := w + 1) (by omega)
      simp only [space]; omega

theorem numCodes_eq_countOf_one {L : List Nat} (h : ∀ v ∈ L, v ≤ 1) :
    numCodes L = countOf L 1 := by
  unfold numCodes countOf
  induction L with
  | nil => simp
  | cons a t ih =>
      have ha := h a (by simp)
      have ih := ih (fun v hv => h v (by simp [hv]))
      rcases (by omega : a = 0 ∨ a = 1) with e | e <;> subst e <;> simp [ih]

theorem numCodes_pos {L : List Nat} {v : Nat} (hv : v ∈ L) (h0 : v ≠ 0) :
    1 ≤ numCodes L := by
  unfold numCodes
  apply List.length_pos_iff.mpr
  intro e
  rw [List.filter_eq_nil_iff] at e
  have := e v hv
  simp [h0] at this

theorem foldl_max_ge :
    ∀ (L : List Nat) (a : Nat), a ≤ L.foldl max a ∧ ∀ v ∈ L, v ≤ L.foldl max a := by
  intro L
  induction L with
  | nil => intro a; simp
  | cons b t ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a b)
      refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
      intro v hv
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hv with e | hv
      · subst e; omega
      · exact h2 v hv

theorem foldl_max_mem :
    ∀ (L : List Nat) (a : Nat), L.foldl max a = a ∨ L.foldl max a ∈ L := by
  intro L
  induction L with
  | nil => intro a; simp
  | cons b t ih =>
      intro a
      simp only [List.foldl_cons]
      rcases ih (max a b) with e | e
      · rw [e]
        rcases Nat.le_total a b with h | h
        · right; rw [Nat.max_eq_right h]; simp
        · left; exact Nat.max_eq_left h
      · right; exact List.mem_cons_of_mem _ e

theorem validCodeLengths_buildOk {L : List Nat} {allow : Bool}
    (valid : ZlibFormat.validCodeLengths L allow = true) :
    BuildOk L ∧ 1 ≤ numCodes L ∧ ∀ v ∈ L, v ≤ 15 := by
  unfold ZlibFormat.validCodeLengths at valid
  generalize hM : ZlibFormat.maxCodeLength L = M at valid
  have hle : ∀ v ∈ L, v ≤ M := by
    rw [← hM]; exact (foldl_max_ge L 0).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨hM15, hM0⟩, hr⟩ := valid
  have hmem : M ∈ L := by
    rcases foldl_max_mem L 0 with e | e
    · exfalso; unfold ZlibFormat.maxCodeLength at hM; omega
    · unfold ZlibFormat.maxCodeLength at hM; rwa [hM] at e
  have hpos := numCodes_pos hmem (by omega)
  refine ⟨?_, hpos, fun v hv => Nat.le_trans (hle v hv) hM15⟩
  split at hr
  · simp at hr
  · rename_i r hrem
    obtain ⟨hnn, hrM⟩ := remaining_space L M 0 1 r hrem (by simp [space])
    simp only [Nat.zero_add] at hnn hrM
    have habove := space_above hle
    have hall : ∀ k, k ≤ 15 → 0 ≤ space L k := by
      intro k hk
      by_cases hkM : k ≤ M
      · exact hnn k (Nat.zero_le _) hkM
      · obtain ⟨d, rfl⟩ : ∃ d, k = M + d := ⟨k - M, by omega⟩
        rw [habove d]
        have := hnn M (Nat.zero_le _) (Nat.le_refl _)
        exact Int.mul_nonneg (Int.pow_nonneg (by decide)) this
    have hb := buildAvail_space L 15 hall
    have h15 : space L 15 = 2 ^ (15 - M) * space L M := by
      rw [← habove]; congr 1; omega
    refine ⟨_, hb, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hr
    by_cases h0 : r = 0
    · subst h0
      have hs0 : space L 15 = 0 := by rw [h15, ← hrM]; simp
      refine ⟨by rw [hs0]; omega, ?_⟩
      rintro ⟨hn, _⟩
      have := space_single hn M
      omega
    · have h1 : M = 1 := by
        rcases hr with e | ⟨_, e⟩
        · exact absurd e h0
        · exact e
      subst h1
      have hnc := numCodes_eq_countOf_one hle
      have hs1 : space L 1 = 2 - countOf L 1 := by simp [space]
      have hc1 : countOf L 1 = 1 := by omega
      exact ⟨by omega, by omega⟩

end Meaning_ValidCodeLengths_
export Meaning_ValidCodeLengths_ (validCodeLengths_buildOk)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeTreesHeadFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

namespace DecodeTreesHeadFormat

theorem norm_eq (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem binaryTotal_add (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem relation_eq (width : Nat) (left right : Int) :
    BV.relation width .eq left right = decide (left % 2 ^ width = right % 2 ^ width) := by
  have hpos : (0 : Int) < 2 ^ width := Int.pow_pos (by decide)
  have hne : (2 ^ width : Int) ≠ 0 := Int.ne_of_gt hpos
  unfold BV.relation
  have key : BitVec.ofInt width left = BitVec.ofInt width right ↔
      left % 2 ^ width = right % 2 ^ width := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofInt] at this
      have h1 := Int.emod_nonneg left hne
      have h2 := Int.emod_nonneg right hne
      push_cast at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt]
      push_cast
      rw [h]
  show (BitVec.ofInt width left == BitVec.ofInt width right) = _
  by_cases hc : left % 2 ^ width = right % 2 ^ width
  · simp [key.mpr hc, hc]
  · simp only [hc, decide_false]
    simpa using fun h => hc (key.mp h)

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := by
  bv_omega

/-- What `readBits` reads fits in its width. -/
theorem readBits_lt : ∀ (n : Nat) (r r' : ZlibFormat.Reader) (v : Nat),
    ZlibFormat.Reader.readBits n r = some (v, r') → v < 2 ^ n
  | 0, r, r', v, h => by
      simp [ZlibFormat.Reader.readBits] at h
      omega
  | n + 1, r, r', v, h => by
      simp only [ZlibFormat.Reader.readBits, ZlibFormat.Reader.readBit, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h
      obtain ⟨⟨b, nx⟩, ⟨b', hb, hg⟩, ⟨⟨hi, fin⟩, hr, he⟩⟩ := h
      obtain ⟨_, hg1, hg2⟩ := hg
      have hb1 : b' ≤ 1 := by
        by_cases c : b' ≤ 1
        · exact c
        · simp [c, guard] at hg1
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hg2
      obtain ⟨rfl, rfl⟩ := hg2
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
      have := readBits_lt n _ _ _ hr
      rw [Nat.pow_succ]
      omega

theorem clcidx_order (i : Nat) :
    (StaticMemory.clcidx.getD i 0).toNat = ZlibFormat.codeLengthOrder.getD i 0 ∧
      ZlibFormat.codeLengthOrder.getD i 0 < 19 := by
  by_cases hi : i < 19
  · revert i; decide
  · simp [StaticMemory.clcidx, ZlibFormat.codeLengthOrder, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    simp

/-- The code length code loop reads what `readCodeLengthAlphabet` reads. -/
theorem codeLengths {srcBase : Int} {src contents : List Int} {bits : List Nat}
    (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (agree : BitsAgree src bits) :
    ∀ (k i : Nat) (h : Hdr) (p : Nat) (L : List Int) (acc alph : List Nat) (r' : ZlibFormat.Reader),
      ReaderAt srcBase src h p → L.length = 320 → acc.length = 19 →
      L.take 19 = acc.map Int.ofNat →
      ZlibFormat.readCodeLengthAlphabet k i ⟨bits, p⟩ acc = some (alph, r') →
      ReaderAt srcBase src ((List.range' i k).foldl (codeLengthStepM contents) (h, L)).1 r'.pos ∧
        r'.bits = bits ∧
        ((List.range' i k).foldl (codeLengthStepM contents) (h, L)).2.length = 320 ∧
        ((List.range' i k).foldl (codeLengthStepM contents) (h, L)).2.take 19 = alph.map Int.ofNat ∧
        alph.length = 19 ∧
        ((List.range' i k).foldl (codeLengthStepM contents) (h, L)).1.destStart = h.destStart ∧
        ((List.range' i k).foldl (codeLengthStepM contents) (h, L)).1.dest = h.dest ∧
        ((List.range' i k).foldl (codeLengthStepM contents) (h, L)).1.destEnd = h.destEnd
  | 0, i, h, p, L, acc, alph, r', reader, hL, hacc, htake, read => by
      simp only [ZlibFormat.readCodeLengthAlphabet, Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      simp [List.range', reader, hL, htake, hacc]
  | k + 1, i, h, p, L, acc, alph, r', reader, hL, hacc, htake, read => by
      simp only [ZlibFormat.readCodeLengthAlphabet] at read
      cases hr : ZlibFormat.Reader.readBits 3 ⟨bits, p⟩ with
      | none => simp [hr] at read
      | some q =>
        obtain ⟨w, next⟩ := q
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at read
        obtain ⟨hnext, hw, -⟩ := readBits_vbits agree hr
        have wlt := readBits_lt 3 _ _ _ hr
        subst hnext
        obtain ⟨g1, g2, g3, g4, g5⟩ :=
          getbitsM_reader (contents := contents) (num := 3) reader bytes source srcNonneg
            (by decide) (by decide)
        obtain ⟨ci, clt⟩ := clcidx_order i
        have step : codeLengthStepM contents (h, L) i =
            ((getbitsM contents h 3).2,
              L.set (ZlibFormat.codeLengthOrder.getD i 0) (w : Int)) := by
          have g1' : (getbitsM contents h 3).1 = (vbitsVal src p 3 : Int) := g1
          simp only [codeLengthStepM, ci, g1']
          rw [norm_eq, ← hw]
          congr 2
          exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
        have hset : ZlibFormat.setAtD acc (ZlibFormat.codeLengthOrder.getD i 0) w =
            acc.set (ZlibFormat.codeLengthOrder.getD i 0) w := by
          simp only [ZlibFormat.setAtD, hacc, clt, if_true]
        rw [hset] at read
        have ih := codeLengths bytes source srcNonneg agree k (i + 1) _ (p + 3)
          (L.set (ZlibFormat.codeLengthOrder.getD i 0) (w : Int)) _ alph r'
          g2 (by simp [hL]) (by simp [hacc])
          (by rw [List.take_set, htake, List.map_set]; rfl) read
        simp only [List.range'_succ, List.foldl_cons, step]
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ?_, ?_, ?_⟩
        · rw [ih.2.2.2.2.2.1, g3]
        · rw [ih.2.2.2.2.2.2.1, g4]
        · rw [ih.2.2.2.2.2.2.2, g5]

theorem sle15 (l : Int) (low : 0 ≤ l) (high : l ≤ 15) : BV.relation 32 .sle l 15 = true := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le low
  have hn : n < 16 := by omega
  clear low high
  revert n
  decide

theorem ule288 (n : Nat) (size : n ≤ 288) : BV.relation 32 .ule (n : Int) 288 = true := by
  bv_omega

theorem countsM_some (L : List Nat) (small : ∀ v ∈ L, v ≤ 15) :
    ∀ (l : List Nat) (c : List Int) (m : Int),
      ∃ x, l.foldl (countStepM (L.map Int.ofNat)) (some (c, m)) = some x := by
  intro l
  induction l with
  | nil => intro c m; exact ⟨_, rfl⟩
  | cons i l ih =>
    intro c m
    have hb : L.getD i 0 ≤ 15 := by
      rw [List.getD_eq_getElem?_getD]
      cases hg : L[i]? with
      | none => simp
      | some v => exact small v (List.mem_of_getElem? hg)
    have hl : lenAt (L.map Int.ofNat) i = (L.getD i 0 : Int) := by
      simp only [lenAt, norm_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
      simp only [List.getD_eq_getElem?_getD] at hb
      cases hg : L[i]? with
      | none => simp
      | some v =>
        rw [hg] at hb
        simp only [Option.map_some, Option.getD_some, Int.ofNat_eq_natCast] at hb ⊢
        exact Int.emod_eq_of_lt (by omega) (by omega)
    have sl := sle15 ((L.getD i 0 : Nat) : Int) (by omega) (by omega)
    simp only [List.foldl_cons, countStepM, hl, sl, if_true]
    rcases Bool.eq_false_or_eq_true (BV.relation 32 .eq ((L.getD i 0 : Nat) : Int) 0) with e | e <;>
      simp only [e, if_true, Bool.false_eq_true, if_false] <;> exact ih _ _

theorem buildTreeM_some (t : Huff) (L : List Nat) (small : ∀ v ∈ L, v ≤ 15)
    (size : L.length ≤ 288) : ∃ x, buildTreeM t (L.map Int.ofNat) L.length = some x := by
  unfold buildTreeM
  rw [if_pos (ule288 _ size), Int.toNat_natCast]
  obtain ⟨x, hx⟩ := countsM_some L small (List.range L.length) (List.replicate 16 0) (BV.norm 32 (-1))
  unfold countsM
  rw [hx]
  obtain ⟨c, m⟩ := x
  simp only
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

theorem maxSymOf_ne {L : List Nat} (pos : 1 ≤ numCodes L) : maxSymOf L ≠ -1 := by
  unfold numCodes at pos
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (by omega : 0 < (L.filter (· != 0)).length)
  rw [List.mem_filter] at hv
  obtain ⟨hvL, hv0⟩ := hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvL
  have mem : i ∈ (List.range L.length).filter fun i => L.getD i 0 != 0 := by
    rw [List.mem_filter, List.mem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact ⟨hi, hv0⟩
  unfold maxSymOf
  cases hF : ((List.range L.length).filter fun i => L.getD i 0 != 0).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hF
    rw [hF] at mem
    simp at mem
  | some x =>
    simp only [Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]
    omega

theorem maxSym_check {t : Huff} (ne : t.maxSymValue ≠ -1) :
    BV.relation 32 .eq (BV.norm 32 t.maxSym) (BV.norm 32 (-1)) = false := by
  have p4 : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [relation_eq, norm_eq, norm_eq, p4]
  apply decide_eq_false
  intro heq
  apply ne
  simp only [Huff.maxSymValue, sint32, norm_eq, p4]
  omega

end DecodeTreesHeadFormat

open DecodeTreesHeadFormat in
theorem decodeTreesHead_format {srcBase : Int} {src contents : List Int} {h : Hdr} {lt : Huff}
    {pos : Nat} {bits : List Nat} {hlitE hdistE hclenE : Nat} {r1 r2 r3 r4 : ZlibFormat.Reader}
    {alphabet : List Nat}
    (reader : ReaderAt srcBase src h pos) (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (agree : BitsAgree src bits) (sized : lt.WellSized)
    (read1 : ZlibFormat.Reader.readBits 5 ⟨bits, pos⟩ = some (hlitE, r1))
    (read2 : r1.readBits 5 = some (hdistE, r2)) (read3 : r2.readBits 4 = some (hclenE, r3))
    (guard1 : hlitE + 257 ≤ 286) (guard2 : hdistE + 1 ≤ 30)
    (read4 : ZlibFormat.readCodeLengthAlphabet (hclenE + 4) 0 r3 (List.replicate 19 0) =
      some (alphabet, r4))
    (valid : ZlibFormat.validCodeLengths alphabet false = true) :
    ∃ h' lengths cltree,
      decodeTreesHeadM contents h lt =
          some (.inr (h', ((hlitE + 257 : Nat) : Int), ((hdistE + 1 : Nat) : Int), lengths, cltree)) ∧
        ReaderAt srcBase src h' r4.pos ∧ r4.bits = bits ∧ lengths.length = 320 ∧
        TreeShape alphabet cltree ∧ BuildOk alphabet ∧ (∀ v ∈ alphabet, v ≤ 15) ∧
        alphabet.length = 19 ∧ cltree.maxSymValue = maxSymOf alphabet ∧
        h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
  have lt1 := readBits_lt 5 _ _ _ read1
  have lt2 := readBits_lt 5 _ _ _ read2
  have lt3 := readBits_lt 4 _ _ _ read3
  obtain ⟨rfl, v1, -⟩ := readBits_vbits agree read1
  obtain ⟨rfl, v2, -⟩ := readBits_vbits agree read2
  obtain ⟨rfl, v3, -⟩ := readBits_vbits agree read3
  obtain ⟨a1, b1, c1, d1, e1⟩ := getbitsBaseM_reader (contents := contents) (num := 5) (base := 257)
    reader bytes source srcNonneg (by decide) (by decide)
  obtain ⟨a2, b2, c2, d2, e2⟩ := getbitsBaseM_reader (contents := contents) (num := 5) (base := 1)
    b1 bytes source srcNonneg (by decide) (by decide)
  obtain ⟨a3, b3, c3, d3, e3⟩ := getbitsBaseM_reader (contents := contents) (num := 4) (base := 4)
    b2 bytes source srcNonneg (by decide) (by decide)
  generalize hg1 : getbitsBaseM contents h 5 257 = g1 at *
  generalize hg2 : getbitsBaseM contents g1.2 5 1 = g2 at *
  generalize hg3 : getbitsBaseM contents g2.2 4 4 = g3 at *
  obtain ⟨x1, h1⟩ := g1
  obtain ⟨x2, h2⟩ := g2
  obtain ⟨x3, h3⟩ := g3
  have p4 : (2 : Int) ^ 32 = 4294967296 := by decide
  have t5 : Int.toNat 5 = 5 := rfl
  have t4 : Int.toNat 4 = 4 := rfl
  simp only [binaryTotal_add, p4, t5, t4] at a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e3 hg2 hg3
  have q1 : x1 = ((hlitE + 257 : Nat) : Int) := by rw [a1, ← v1]; omega
  have q2 : x2 = ((hdistE + 1 : Nat) : Int) := by rw [a2, ← v2]; omega
  have q3 : x3 = ((hclenE + 4 : Nat) : Int) := by rw [a3, ← v3]; omega
  subst q1 q2 q3
  have guard : (BV.relation 32 .ult 286 ((hlitE + 257 : Nat) : Int) ||
      BV.relation 32 .ult 30 ((hdistE + 1 : Nat) : Int)) = false := by
    simp only [relation_ult, p4]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [decodeTreesHeadM, hg1, hg2, hg3, guard, Bool.false_eq_true, if_false,
    Int.toNat_natCast, List.range_eq_range']
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := codeLengths (contents := contents) bytes source srcNonneg
    agree (hclenE + 4) 0 h3 (pos + 5 + 5 + 4) (List.replicate 320 0) (List.replicate 19 0)
    alphabet r4 b3 (List.length_replicate ..) (List.length_replicate ..)
    (by simp only [List.take_replicate, List.map_replicate]; rfl) read4
  generalize List.foldl (codeLengthStepM contents) (h3, List.replicate 320 0)
    (List.range' 0 (hclenE + 4)) = res at *
  obtain ⟨h', lengths⟩ := res
  simp only at f1 f3 f4 f6 f7 f8 ⊢
  rw [f4]
  obtain ⟨ok, npos, small⟩ := validCodeLengths_buildOk valid
  obtain ⟨⟨res, t'⟩, hx⟩ := buildTreeM_some lt alphabet small (by omega)
  have shape := buildTreeM_shape sized small (by omega) hx
  have c19 : ((19 : Nat) : Int) = 19 := rfl
  rw [f5, c19] at hx
  rw [hx]
  have rok := shape.1.mpr ok
  obtain ⟨ts, tm⟩ := shape.2 rok
  have chk := maxSym_check (t := t') (by rw [tm]; exact maxSymOf_ne npos)
  simp only [rok, ne_eq, not_true_eq_false, if_false, chk, Bool.false_eq_true]
  refine ⟨h', lengths, t', rfl, f1, f2, f3, ts, ok, small, f5, tm, ?_, ?_, ?_⟩
  · rw [f6, c3, c2, c1]
  · rw [f7, d3, d2, d1]
  · rw [f8, e3, e2, e1]

end Meaning_DecodeTreesHeadFormat_
export Meaning_DecodeTreesHeadFormat_ (decodeTreesHead_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_LengthsLoopFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem bt_add32 (a b : Int) : BV.binaryTotal 32 .add a b = (a + b) % 4294967296 := by
  bv_omega

theorem bt_sub32 (a b : Int) : BV.binaryTotal 32 .sub a b = (a - b) % 4294967296 := by
  bv_omega

theorem rel_eq32 (a b : Int) :
    BV.relation 32 .eq a b = decide (a % 4294967296 = b % 4294967296) := by
  bv_omega

theorem rel_ult32 (a b : Int) (ha : 0 ≤ a ∧ a < 4294967296) (hb : 0 ≤ b ∧ b < 4294967296) :
    BV.relation 32 .ult a b = decide (a < b) := by
  bv_omega

theorem rel_slt_norm (m s : Int) (hs : 0 ≤ s ∧ s < 2147483648) :
    BV.relation 32 .slt (BV.norm 32 m) s = decide (sint32 m < s) := by
  bv_omega

theorem lt_of_getD_ne {L : List Nat} {s : Nat} (h : L.getD s 0 ≠ 0) : s < L.length := by
  rcases Nat.lt_or_ge s L.length with h' | h'
  · exact h'
  · exact absurd (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h']) h

theorem le_getLast_of_pairwise :
    ∀ (l : List Nat), l.Pairwise (· < ·) → ∀ s ∈ l, ∃ x, l.getLast? = some x ∧ s ≤ x := by
  intro l
  induction l with
  | nil => intro _ s hs; simp at hs
  | cons a l ih =>
    intro hp s hs
    rcases List.pairwise_cons.mp hp with ⟨ha, hl⟩
    cases l with
    | nil =>
      simp at hs; subst hs; exact ⟨s, by simp, Nat.le_refl _⟩
    | cons b l' =>
      have hb : b ∈ b :: l' := List.mem_cons_self
      rcases List.mem_cons.mp hs with hs | hs
      · obtain ⟨x, hx, hbx⟩ := ih hl b hb
        refine ⟨x, ?_, ?_⟩
        · rw [List.getLast?_cons_cons]; exact hx
        · have := ha b hb; omega
      · obtain ⟨x, hx, hsx⟩ := ih hl s hs
        exact ⟨x, by rw [List.getLast?_cons_cons]; exact hx, hsx⟩

theorem le_maxSymOf {L : List Nat} {s : Nat} (h : L.getD s 0 ≠ 0) : (s : Int) ≤ maxSymOf L := by
  unfold maxSymOf
  have hs : s ∈ (List.range L.length).filter fun i => L.getD i 0 != 0 := by
    simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
    exact ⟨lt_of_getD_ne h, h⟩
  obtain ⟨x, hx, hsx⟩ := le_getLast_of_pairwise _
    ((List.pairwise_lt_range).filter _) s hs
  rw [hx]
  simp only [Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]
  omega

theorem take_set_succ {l : List Int} {i : Nat} (x : Int) (hi : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    rw [List.getElem_take, List.getElem_set]
    by_cases hj : j = i
    · subst hj
      rw [List.getElem_append_right (by simp; omega)]
      simp
    · have : j < i := by omega
      rw [if_neg (Ne.symm hj), List.getElem_append_left (by simp; omega), List.getElem_take]

theorem repeat_fold (lengths : List Int) (n : Nat) (x : Int) :
    ∀ k : Nat, n + k ≤ lengths.length →
      ((List.range k).foldl (fun acc j => acc.set (n + j) x) lengths).length = lengths.length ∧
      ((List.range k).foldl (fun acc j => acc.set (n + j) x) lengths).take (n + k) =
        lengths.take n ++ List.replicate k x
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := repeat_fold lengths n x k (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [List.length_set, ih1], ?_⟩
    rw [show n + (k + 1) = (n + k) + 1 by omega, take_set_succ x (by omega), ih2,
      List.replicate_succ', List.append_assoc]

theorem repeatLengthsM_spec (lengths : List Int) (n k : Nat) (v : Int)
    (hk : n + k ≤ lengths.length) :
    (repeatLengthsM lengths n k v).length = lengths.length ∧
      (repeatLengthsM lengths n k v).take (n + k) =
        lengths.take n ++ List.replicate k (BV.norm 8 v) := by
  unfold repeatLengthsM
  simp only [Int.toNat_natCast]
  exact repeat_fold lengths n _ k hk

theorem appendRepeated_some {values : List Nat} {v c limit : Nat} {e : List Nat}
    (h : ZlibFormat.appendRepeated values v c limit = some e) :
    values.length + c ≤ limit ∧ e = values ++ List.replicate c v := by
  unfold ZlibFormat.appendRepeated at h
  by_cases hc : values.length + c ≤ limit
  · simp only [hc, if_true, Option.some.injEq] at h
    exact ⟨hc, h.symm⟩
  · simp [hc] at h

theorem getLastD_mem {values : List Nat} (h : values ≠ []) : values.getLastD 0 ∈ values := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.getLast_mem h

theorem last_written {lengths : List Int} {values : List Nat}
    (written : lengths.take values.length = values.map Int.ofNat) (h : values ≠ []) :
    lengths.getD (values.length - 1) 0 = ((values.getLastD 0 : Nat) : Int) := by
  have hlen : values.length - 1 < values.length := by
    cases values with
    | nil => exact absurd rfl h
    | cons a l => simp
  have e : lengths.getD (values.length - 1) 0 =
      (lengths.take values.length).getD (values.length - 1) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlen, if_true]
  rw [e, written, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, List.getLast_eq_getElem]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]

theorem format_length {alphabet : List Nat} {limit : Nat} :
    ∀ (ffuel : Nat) (r : ZlibFormat.Reader) (values F : List Nat) (rF : ZlibFormat.Reader),
      ZlibFormat.readEncodedLengths alphabet limit ffuel r values = some (F, rF) →
      values.length ≤ limit ∧ F.length = limit := by
  intro ffuel
  induction ffuel with
  | zero => intro r values F rF h; simp [ZlibFormat.readEncodedLengths] at h
  | succ ffuel ih =>
    intro r values F rF h
    simp only [ZlibFormat.readEncodedLengths] at h
    by_cases hn : values.length = limit
    · simp only [hn, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨by omega, hn⟩
    · rw [if_neg hn] at h
      cases hd : ZlibFormat.decodeSymbol alphabet r with
      | none => simp [hd] at h
      | some p =>
        obtain ⟨symbol, next⟩ := p
        simp only [hd, Option.bind_eq_bind, Option.bind_some] at h
        have rep : ∀ (v c : Nat) (e : List Nat) (r' : ZlibFormat.Reader),
            ZlibFormat.appendRepeated values v c limit = some e →
            ZlibFormat.readEncodedLengths alphabet limit ffuel r' e = some (F, rF) →
            values.length ≤ limit ∧ F.length = limit := by
          intro v c e r' ha hr
          have := (appendRepeated_some ha).1
          exact ⟨by omega, (ih _ _ _ _ hr).2⟩
        by_cases h15 : symbol ≤ 15
        · rw [if_pos h15] at h
          have := ih _ _ _ _ h; simp at this; omega
        rw [if_neg h15] at h
        by_cases h16 : symbol = 16
        · rw [if_pos h16] at h
          obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨x, r'⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
          exact rep _ _ _ _ he h
        rw [if_neg h16] at h
        by_cases h17 : symbol = 17
        · rw [if_pos h17] at h
          obtain ⟨⟨x, r'⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
          exact rep _ _ _ _ he h
        rw [if_neg h17] at h
        by_cases h18 : symbol = 18
        · rw [if_pos h18] at h
          obtain ⟨⟨x, r'⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
          exact rep _ _ _ _ he h
        rw [if_neg h18] at h
        simp at h

theorem lengthsLoop_format {srcBase : Int} {src contents : List Int} {h : Hdr} {cltree : Huff}
    {alphabet values lengthsF : List Nat} {lengths : List Int} {pos : Nat} {bits : List Nat}
    {total : Int} {limit fuel ffuel : Nat} {rF : ZlibFormat.Reader}
    (reader : ReaderAt srcBase src h pos) (bytes : ByteString src)
    (source : slice contents srcBase src.length = src) (srcNonneg : 0 ≤ srcBase)
    (agree : BitsAgree src bits)
    (shape : TreeShape alphabet cltree) (ok : BuildOk alphabet) (small : ∀ v ∈ alphabet, v ≤ 15)
    (size : alphabet.length = 19) (maxSym : cltree.maxSymValue = maxSymOf alphabet)
    (sizeL : lengths.length = 320) (written : lengths.take values.length = values.map Int.ofNat)
    (valuesSmall : ∀ v ∈ values, v ≤ 15)
    (limitIs : total = (limit : Int)) (limitHigh : limit ≤ 316)
    (enough : limit + 1 ≤ values.length + fuel)
    (format : ZlibFormat.readEncodedLengths alphabet limit ffuel ⟨bits, pos⟩ values =
      some (lengthsF, rF)) :
    ∃ h' lengths',
      lengthsLoopM contents cltree total fuel (values.length : Int) h lengths = some (.done h' lengths') ∧
        ReaderAt srcBase src h' rF.pos ∧ rF.bits = bits ∧ lengthsF.length = limit ∧
        lengths'.take limit = lengthsF.map Int.ofNat ∧ lengths'.length = 320 ∧
        h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
  subst limitIs
  induction ffuel generalizing pos h values lengths fuel with
  | zero => simp [ZlibFormat.readEncodedLengths] at format
  | succ ffuel ih =>
    obtain ⟨hle, hFlen⟩ := format_length _ _ _ _ _ format
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [ZlibFormat.readEncodedLengths] at format
    by_cases hn : values.length = limit
    · simp only [hn, if_true, Option.some.injEq, Prod.mk.injEq] at format
      obtain ⟨rfl, rfl⟩ := format
      refine ⟨h, lengths, ?_, reader, rfl, hFlen, by rw [← hn]; exact written, sizeL, rfl, rfl, rfl⟩
      simp only [lengthsLoopM]
      rw [rel_ult32 _ _ (by omega) (by omega)]
      simp [hn]
    · rw [if_neg hn] at format
      have hnum : values.length < limit := by omega
      have cont : ∀ (k v : Nat) (h2 : Hdr) (np : Nat), 1 ≤ k → values.length + k ≤ limit → v ≤ 15 →
          ReaderAt srcBase src h2 np → h2.destStart = h.destStart → h2.dest = h.dest →
          h2.destEnd = h.destEnd →
          ZlibFormat.readEncodedLengths alphabet limit ffuel ⟨bits, np⟩
            (values ++ List.replicate k v) = some (lengthsF, rF) →
          lengthsLoopM contents cltree limit (fuel' + 1) values.length h lengths =
            lengthsLoopM contents cltree limit fuel' ((values.length + k : Nat) : Int) h2
              (repeatLengthsM lengths values.length k v) →
          ∃ h' lengths',
            lengthsLoopM contents cltree limit (fuel' + 1) values.length h lengths =
                some (.done h' lengths') ∧
              ReaderAt srcBase src h' rF.pos ∧ rF.bits = bits ∧ lengthsF.length = limit ∧
              lengths'.take limit = lengthsF.map Int.ofNat ∧ lengths'.length = 320 ∧
              h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
        intro k v h2 np hk1 hkle hv r2 hds hdd hde fmt step
        obtain ⟨len', take'⟩ := repeatLengthsM_spec lengths values.length k v (by omega)
        have e : (values ++ List.replicate k v).length = values.length + k := by simp
        have nv : BV.norm 8 (v : Int) = v := by rw [norm_eqw]; exact Int.emod_eq_of_lt (by omega) (by simp; omega)
        obtain ⟨h', L', run, r', b', fl', t', l', d1, d2, d3⟩ :=
          ih (h := h2) (values := values ++ List.replicate k v)
            (lengths := repeatLengthsM lengths values.length k v) (pos := np) (fuel := fuel') r2
            (by rw [len', sizeL])
            (by rw [e, take', written, nv]; simp)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact valuesSmall x hx
              · rw [List.eq_of_mem_replicate hx]; exact hv)
            (by rw [e]; omega) fmt
        rw [e] at run
        exact ⟨h', L', by rw [step]; exact run, r', b', fl', t', l', by rw [d1, hds], by rw [d2, hdd],
          by rw [d3, hde]⟩
      cases hd : ZlibFormat.decodeSymbol alphabet ⟨bits, pos⟩ with
      | none => simp [hd] at format
      | some p =>
        obtain ⟨symbol, ⟨nb, np⟩⟩ := p
        simp only [hd, Option.bind_eq_bind, Option.bind_some] at format
        obtain ⟨h1, hm, hr1, hnext, -, hnz, -, hs1, hd1, he1⟩ :=
          decodeSym_format reader bytes source srcNonneg agree shape ok small (by omega) hd
        simp only [ZlibFormat.Reader.mk.injEq, and_true] at hnext
        subst hnext
        have hsym19 : symbol < 19 := size ▸ lt_of_getD_ne hnz
        have hsymMax := le_maxSymOf hnz
        unfold Huff.maxSymValue at maxSym
        have u1 : BV.relation 32 .ult (values.length : Int) (limit : Int) = true := by
          rw [rel_ult32 _ _ (by omega) (by omega)]; simp; omega
        have u2 : BV.relation 32 .slt (BV.norm 32 cltree.maxSym) (symbol : Int) = false := by
          rw [rel_slt_norm _ _ (by omega)]; simp; omega
        have e16 : BV.relation 32 .eq (symbol : Int) 16 = decide (symbol = 16) := by
          rw [rel_eq32]; simp only [decide_eq_decide]; omega
        have e17 : BV.relation 32 .eq (symbol : Int) 17 = decide (symbol = 17) := by
          rw [rel_eq32]; simp only [decide_eq_decide]; omega
        have e18 : BV.relation 32 .eq (symbol : Int) 18 = decide (symbol = 18) := by
          rw [rel_eq32]; simp only [decide_eq_decide]; omega
        have chk : ∀ k : Nat, values.length + k ≤ limit →
            BV.relation 32 .ult (BV.binaryTotal 32 .sub (limit : Int) (values.length : Int)) (k : Int)
              = false := by
          intro k hk
          have m : ((limit : Int) - values.length) % 4294967296 = limit - values.length :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [bt_sub32, m, rel_ult32 _ _ (by omega) (by omega)]
          simp only [decide_eq_false_iff_not]
          omega
        have add : ∀ k : Nat, k ≤ 316 →
            BV.binaryTotal 32 .add (values.length : Int) (k : Int) = ((values.length + k : Nat) : Int) := by
          intro k hk
          have m : ((values.length : Int) + k) % 4294967296 = values.length + k :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [bt_add32, m]
          push_cast; rfl
        by_cases h15 : symbol ≤ 15
        · rw [if_pos h15] at format
          apply cont 1 symbol h1 np (by omega) (by omega) h15 hr1 hs1 hd1 he1 format
          simp only [lengthsLoopM, u1, if_true, hm, u2, Bool.false_eq_true, if_false,
            e16, e17, e18]
          simp only [show symbol ≠ 16 by omega, show symbol ≠ 17 by omega, show symbol ≠ 18 by omega,
            decide_false, Bool.false_eq_true, if_false]
          have c1 := chk 1 (by omega)
          have a1 := add 1 (by omega)
          simp only [Int.natCast_one] at c1 a1
          rw [c1, a1]
          rfl
        rw [if_neg h15] at format
        by_cases h16 : symbol = 16
        · rw [if_pos h16] at format
          obtain ⟨u, hg, format⟩ := Option.bind_eq_some_iff.mp format
          have hne : values ≠ [] := by
            intro e; subst e; simp [guard, failure] at hg
          obtain ⟨⟨x, r'⟩, hrb, format⟩ := Option.bind_eq_some_iff.mp format
          obtain ⟨hr', hx, -⟩ := readBits_vbits agree hrb
          obtain ⟨ext, he, format⟩ := Option.bind_eq_some_iff.mp format
          obtain ⟨hk, rfl⟩ := appendRepeated_some he
          obtain ⟨g1, g2, g3, g4, g5⟩ := getbitsBaseM_reader (contents := contents) (base := 3)
            hr1 bytes source srcNonneg (num := 2) (by omega) (by omega)
          simp only [hr'] at format
          simp only [show (2 : Int).toNat = 2 from rfl] at g1 g2
          have lastSmall := valuesSmall _ (getLastD_mem hne)
          apply cont (x + 3) (values.getLastD 0) _ (np + 2) (by omega) hk lastSmall g2
            (by rw [g3, hs1]) (by rw [g4, hd1]) (by rw [g5, he1]) format
          have z : BV.relation 32 .eq (values.length : Int) 0 = false := by
            rw [rel_eq32]; simp only [decide_eq_false_iff_not]
            have : values.length ≠ 0 := by simpa using hne
            omega
          have v1 : (BV.binaryTotal 32 .sub (values.length : Int) 1).toNat = values.length - 1 := by
            rw [bt_sub32]
            have : values.length ≠ 0 := by simpa using hne
            have m : ((values.length : Int) - 1) % 4294967296 = values.length - 1 :=
              Int.emod_eq_of_lt (by omega) (by omega)
            rw [m]; omega
          have lv : lenAt lengths (BV.binaryTotal 32 .sub (values.length : Int) 1).toNat =
              ((values.getLastD 0 : Nat) : Int) := by
            rw [v1, lenAt, last_written written hne, norm_eqw]
            exact Int.emod_eq_of_lt (by omega) (by show _ < (256 : Int); omega)
          have r1 : (getbitsBaseM contents h1 2 3).1 = ((x + 3 : Nat) : Int) := by
            rw [g1, bt_add32, ← hx]
            have m : (3 + (x : Int)) % 4294967296 = 3 + x := Int.emod_eq_of_lt (by omega) (by omega)
            rw [m]; push_cast; omega
          simp only [lengthsLoopM, u1, if_true, hm, u2, Bool.false_eq_true, if_false, e16,
            decide_eq_true h16, z]
          rw [r1, chk (x + 3) hk, add (x + 3) (by omega), lv]
          rfl
        rw [if_neg h16] at format
        by_cases h17 : symbol = 17
        · rw [if_pos h17] at format
          obtain ⟨⟨x, r'⟩, hrb, format⟩ := Option.bind_eq_some_iff.mp format
          obtain ⟨hr', hx, -⟩ := readBits_vbits agree hrb
          obtain ⟨ext, he, format⟩ := Option.bind_eq_some_iff.mp format
          obtain ⟨hk, rfl⟩ := appendRepeated_some he
          obtain ⟨g1, g2, g3, g4, g5⟩ := getbitsBaseM_reader (contents := contents) (base := 3)
            hr1 bytes source srcNonneg (num := 3) (by omega) (by omega)
          simp only [hr'] at format
          simp only [show (3 : Int).toNat = 3 from rfl] at g1 g2
          apply cont (x + 3) 0 _ (np + 3) (by omega) hk (by omega) g2
            (by rw [g3, hs1]) (by rw [g4, hd1]) (by rw [g5, he1]) format
          have r1 : (getbitsBaseM contents h1 3 3).1 = ((x + 3 : Nat) : Int) := by
            rw [g1, bt_add32, ← hx]
            have m : (3 + (x : Int)) % 4294967296 = 3 + x :=
              Int.emod_eq_of_lt (by omega) (by omega)
            rw [m]; push_cast; omega
          simp only [lengthsLoopM, u1, if_true, hm, u2, Bool.false_eq_true, if_false, e16, e17, e18,
            decide_eq_true h17, show symbol ≠ 16 by omega,
            decide_false]
          rw [r1, chk (x + 3) hk, add (x + 3) (by omega)]
          rfl
        rw [if_neg h17] at format
        by_cases h18 : symbol = 18
        · rw [if_pos h18] at format
          obtain ⟨⟨x, r'⟩, hrb, format⟩ := Option.bind_eq_some_iff.mp format
          obtain ⟨hr', hx, -⟩ := readBits_vbits agree hrb
          obtain ⟨ext, he, format⟩ := Option.bind_eq_some_iff.mp format
          obtain ⟨hk, rfl⟩ := appendRepeated_some he
          obtain ⟨g1, g2, g3, g4, g5⟩ := getbitsBaseM_reader (contents := contents) (base := 11)
            hr1 bytes source srcNonneg (num := 7) (by omega) (by omega)
          simp only [hr'] at format
          simp only [show (7 : Int).toNat = 7 from rfl] at g1 g2
          apply cont (x + 11) 0 _ (np + 7) (by omega) hk (by omega) g2
            (by rw [g3, hs1]) (by rw [g4, hd1]) (by rw [g5, he1]) format
          have r1 : (getbitsBaseM contents h1 7 11).1 = ((x + 11 : Nat) : Int) := by
            rw [g1, bt_add32, ← hx]
            have m : (11 + (x : Int)) % 4294967296 = 11 + x :=
              Int.emod_eq_of_lt (by omega) (by omega)
            rw [m]; push_cast; omega
          simp only [lengthsLoopM, u1, if_true, hm, u2, Bool.false_eq_true, if_false, e16, e17, e18,
            decide_eq_true h18, show symbol ≠ 16 by omega, show symbol ≠ 17 by omega,
            decide_false]
          rw [r1, chk (x + 11) hk, add (x + 11) (by omega)]
          rfl
        rw [if_neg h18] at format
        omega

end Meaning_LengthsLoopFormat_
export Meaning_LengthsLoopFormat_ (lengthsLoop_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeTreesFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem dtf_norm_eqw (width : Nat) (value : Int) :
    BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem dtf_rel_eq32 (a b : Int) :
    BV.relation 32 .eq a b = decide (a % 4294967296 = b % 4294967296) := by
  bv_omega

theorem dtf_rel_ule32 (n : Nat) (h : n ≤ 288) :
    BV.relation 32 .ule (n : Int) 288 = true := by
  bv_omega

theorem dtf_add32 (a b : Nat) (h : a + b < 4294967296) :
    BV.binaryTotal 32 .add (a : Int) (b : Int) = ((a + b : Nat) : Int) := by
  bv_omega

theorem dtf_sle15 (v : Int) (lo : 0 ≤ v) (hi : v ≤ 15) :
    BV.relation 32 .sle (BV.norm 8 v) 15 = true := by
  have all : ∀ k : Fin 16, BV.relation 32 .sle (BV.norm 8 ((k : Nat) : Int)) 15 = true := by
    decide
  have := all ⟨v.toNat, by omega⟩
  simpa [Int.toNat_of_nonneg lo] using this

theorem dtf_guard {p : Prop} [Decidable p] {u : Unit}
    (g : (guard p : Option Unit) = some u) : p := by
  by_cases hc : p
  · exact hc
  · simp [guard, hc] at g

theorem dtf_countsM_len {ls : List Int} {num : Nat} {c : List Int} {m : Int}
    (counted : countsM ls num = some (c, m)) : c.length = 16 := by
  unfold countsM at counted
  suffices H : ∀ (l : List Nat) (acc : Option (List Int × Int)),
      (∀ c m, acc = some (c, m) → c.length = 16) →
      ∀ c m, l.foldl (countStepM ls) acc = some (c, m) → c.length = 16 from
    H _ _ (by intro c m h; cases h; simp) _ _ counted
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons i l ih =>
    intro acc h
    apply ih
    intro c m hs
    simp only [countStepM] at hs
    split at hs
    · cases hs
    · rename_i c0 m0
      have h0 := h c0 m0 rfl
      split at hs
      · split at hs
        · cases hs; exact h0
        · cases hs; simp [h0]
      · cases hs

theorem dtf_countsM_some (ls : List Int) (num : Nat)
    (small : ∀ i, i < num → 0 ≤ ls.getD i 0 ∧ ls.getD i 0 ≤ 15) :
    ∃ c m, countsM ls num = some (c, m) := by
  unfold countsM
  suffices H : ∀ (l : List Nat), (∀ i ∈ l, i < num) → ∀ c m,
      ∃ c' m', l.foldl (countStepM ls) (some (c, m)) = some (c', m') from
    H _ (fun i hi => List.mem_range.mp hi) _ _
  intro l
  induction l with
  | nil => intro _ c m; exact ⟨c, m, rfl⟩
  | cons i l ih =>
    intro hl c m
    have hs := small i (hl i (by simp))
    have hl' : ∀ j ∈ l, j < num := fun j hj => hl j (by simp [hj])
    simp only [List.foldl_cons, countStepM]
    rw [show BV.relation 32 .sle (lenAt ls i) 15 = true from dtf_sle15 _ hs.1 hs.2, if_pos rfl]
    split
    · exact ih hl' c m
    · exact ih hl' _ _

theorem dtf_fillM_length (ls : List Int) (num : Nat) (offs syms : List Int) :
    (fillM ls num offs syms).2.length = syms.length := by
  unfold fillM
  suffices H : ∀ (l : List Nat) (acc : List Int × List Int),
      (l.foldl (fillStepM ls) acc).2.length = acc.2.length from H _ _
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons i l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    unfold fillStepM
    dsimp only
    split <;> simp

theorem dtf_buildTreeM_sized {t t' : Huff} {ls : List Int} {num r : Int}
    (sized : t.WellSized) (built : buildTreeM t ls num = some (r, t')) : t'.WellSized := by
  unfold buildTreeM at built
  split at built
  · split at built
    · cases built
    · rename_i c m hc
      have hlen := dtf_countsM_len hc
      simp only at built
      split at built
      · cases built; exact ⟨hlen, sized.2⟩
      · split at built
        · cases built; exact ⟨hlen, sized.2⟩
        · split at built
          · cases built
            simp [singleCodeM, Huff.WellSized, hlen, dtf_fillM_length, sized.2]
          · cases built
            simp [Huff.WellSized, hlen, dtf_fillM_length, sized.2]
  · cases built

theorem dtf_buildTreeM_some {t : Huff} {L : List Nat}
    (small : ∀ v ∈ L, v ≤ 15) (size : L.length ≤ 288) :
    ∃ r t', buildTreeM t (L.map Int.ofNat) L.length = some (r, t') := by
  obtain ⟨c, m, hc⟩ := dtf_countsM_some (L.map Int.ofNat) L.length (fun i hi => by
    have e : (L.map Int.ofNat).getD i 0 = (L[i] : Int) := by simp [hi]
    have := small _ (List.getElem_mem hi)
    omega)
  unfold buildTreeM
  rw [dtf_rel_ule32 _ size, if_pos rfl, Int.toNat_natCast, hc]
  simp only
  split
  · exact ⟨_, _, rfl⟩
  · split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

theorem dtf_head_sized {contents : List Int} {h h' : Hdr} {lt t : Huff} {a b : Int}
    {ls : List Int} (sized : lt.WellSized)
    (head : decodeTreesHeadM contents h lt = some (.inr (h', a, b, ls, t))) : t.WellSized := by
  unfold decodeTreesHeadM at head
  simp only at head
  split at head
  · cases head
  · split at head
    · cases head
    · rename_i res t0 hb
      split at head
      · cases head
      · split at head
        · cases head
        · cases head
          exact dtf_buildTreeM_sized sized hb

theorem dtf_last_ge : ∀ (l : List Nat), l.Pairwise (· < ·) → ∀ x ∈ l, ∀ y,
    l.getLast? = some y → x ≤ y
  | [], _, x, hx, _, _ => by cases hx
  | [a], _, x, hx, y, hy => by simp at hx hy; omega
  | a :: b :: t, hp, x, hx, y, hy => by
      have hy' : (b :: t).getLast? = some y := by simpa [List.getLast?_cons_cons] using hy
      have hp' : (b :: t).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      rcases List.mem_cons.mp hx with rfl | hx
      · have hyin := List.mem_of_getLast? hy'
        exact Nat.le_of_lt ((List.pairwise_cons.mp hp).1 y hyin)
      · exact dtf_last_ge (b :: t) hp' x hx y hy'

theorem dtf_le_maxSymOf {L : List Nat} {s : Nat} (nz : L.getD s 0 ≠ 0) :
    (s : Int) ≤ maxSymOf L := by
  have hs : s < L.length := by
    by_cases h : s < L.length
    · exact h
    · simp [List.getD_eq_getElem?_getD, h] at nz
  have mem : s ∈ (List.range L.length).filter fun i => L.getD i 0 != 0 := by
    have nz' : L[s] ≠ 0 := by simpa [List.getD_eq_getElem?_getD, hs] using nz
    simp [List.mem_filter, hs, nz']
  have pw : ((List.range L.length).filter fun i => L.getD i 0 != 0).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  unfold maxSymOf
  cases hl : ((List.range L.length).filter fun i => L.getD i 0 != 0).getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hl; rw [hl] at mem; cases mem
  | some y => simp; exact dtf_last_ge _ pw s mem y hl

theorem dtf_exists_nz {L : List Nat} (h : 1 ≤ numCodes L) : ∃ s, L.getD s 0 ≠ 0 := by
  unfold numCodes at h
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (by omega : 0 < (L.filter (· != 0)).length)
  rw [List.mem_filter] at hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv.1
  exact ⟨i, by simp [hi]; simpa using hv.2⟩

theorem dtf_source {e : InflateEnv} {contents : List Int} (env : EnvOk e)
    (framed : Advance e.d e.start contents) : slice contents e.srcBase e.src.length = e.src := by
  obtain ⟨-, -, -, ff1, srcFit, -, destFit, disj, dFit, srcSlice, -, hdr0⟩ := env
  obtain ⟨hlen, ⟨-, -, -, hde, -, sane⟩, hcells⟩ := framed
  have ffNonneg : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have destLe : (hdrOf contents e.d).dest ≤ e.destBase + e.cap := by
    have := sane.2.2.2.2
    rw [hde, hdr0] at this
    exact this
  have size0 : (0 : Int) ≤ Data.size := by decide
  rw [hdr0] at hcells
  simp only at hcells
  rw [← srcSlice]
  unfold slice
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop] at h1
    have hc := hcells (e.srcBase + i) (by omega) (by omega) (by
      unfold Disjoint at disj
      omega)
    unfold cell at hc
    rw [show (e.srcBase + (i : Int)).toNat = e.srcBase.toNat + i by omega] at hc
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hc
    simpa using hc

theorem dtf_tree_sized {contents : List Int} {t : Int} (nonneg : 0 ≤ t)
    (fits : t + 305 ≤ contents.length) : (treeOf contents t).WellSized := by
  simp only [treeOf, Huff.ofCells, Huff.WellSized, slice, Tree.size, List.length_take,
    List.length_drop]
  omega

theorem decodeTrees_format {e : InflateEnv} {contents : List Int} {pos : Nat} {bits : List Nat}
    {Llit Ldist : List Nat} {rF : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents)
    (reader : ReaderAt e.srcBase e.src (hdrOf contents e.d) pos) (agree : BitsAgree e.src bits)
    (format : ZlibFormat.readDynamicTrees ⟨bits, pos⟩ = some (Llit, Ldist, rF)) :
    ∃ h lt dt,
      decodeTreesM contents (hdrOf contents e.d) (treeOf contents (e.d + Data.ltree))
          (treeOf contents (e.d + Data.dtree)) = some (TINF_OK, h, lt, dt) ∧
        ReaderAt e.srcBase e.src h rF.pos ∧ rF.bits = bits ∧ BlockTrees lt dt Llit Ldist := by
  simp only [ZlibFormat.readDynamicTrees, bind, Option.bind_eq_some_iff, Prod.exists, pure,
    Option.some.injEq, Prod.mk.injEq] at format
  obtain ⟨hlitE, r1, read1, hdistE, r2, read2, hclenE, r3, read3, _, g1, _, g2, alphabet, r4,
    read4, _, g3, lengthsF, rF', read5, _, g4, _, g5, _, g6, hL, hD, hr⟩ := format
  subst hr hL hD
  have guard1 : hlitE + 257 ≤ 286 := dtf_guard g1
  have guard2 : hdistE + 1 ≤ 30 := dtf_guard g2
  have valid := dtf_guard g3
  have lit256 := dtf_guard g4
  obtain ⟨okL, -, smallL⟩ := validCodeLengths_buildOk (dtf_guard g5)
  obtain ⟨okD, numD, smallD⟩ := validCodeLengths_buildOk (dtf_guard g6)
  have env' := env
  obtain ⟨bytes, -, -, ff1, srcFit, -, -, -, dFit, -, -, -⟩ := env'
  have ffNonneg : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have srcNonneg : 0 ≤ e.srcBase := by omega
  have source := dtf_source env framed
  have hlenC : contents.length = e.start.length := framed.1
  have ltSized : (treeOf contents (e.d + Data.ltree)).WellSized :=
    dtf_tree_sized (by simp [Data.ltree]; omega)
      (by simp [Data.size, Data.dtree, Data.ltree, Tree.size] at dFit ⊢; omega)
  have dtSized : (treeOf contents (e.d + Data.dtree)).WellSized :=
    dtf_tree_sized (by simp [Data.dtree, Data.ltree, Tree.size]; omega)
      (by simp [Data.size, Data.dtree, Data.ltree, Tree.size] at dFit ⊢; omega)
  obtain ⟨h1, lengths, cltree, head, reader1, bits4, len320, shape, ok, small, size, maxSym,
    -, -, -⟩ := decodeTreesHead_format reader bytes source srcNonneg agree ltSized read1 read2
      read3 guard1 guard2 read4 valid
  have cltSized := dtf_head_sized ltSized head
  obtain ⟨r4bits, r4pos⟩ := r4
  simp only at bits4 reader1
  subst bits4
  have limitIs : BV.binaryTotal 32 .add ((hlitE + 257 : Nat) : Int) ((hdistE + 1 : Nat) : Int) =
      ((hlitE + 257 + (hdistE + 1) : Nat) : Int) := dtf_add32 _ _ (by omega)
  obtain ⟨h2, lengths', loop, reader2, bitsF, lenF, take', len', -, -, -⟩ :=
    lengthsLoop_format (values := []) (fuel := 320) reader1 bytes source srcNonneg agree shape ok
      small size maxSym len320 (by simp) (by simp) limitIs (by omega) (by simp; omega) read5
  simp only [List.length_nil, Int.natCast_zero] at loop
  -- the literal lengths
  have takeL : lengths'.take (hlitE + 257) = (lengthsF.take (hlitE + 257)).map Int.ofNat := by
    have e1 : lengths'.take (hlitE + 257) =
        (lengths'.take (hlitE + 257 + (hdistE + 1))).take (hlitE + 257) := by
      rw [List.take_take]; congr 1; omega
    rw [e1, take', List.map_take]
  have lenL : (lengthsF.take (hlitE + 257)).length = hlitE + 257 := by
    simp only [List.length_take, lenF]; omega
  have dropD : (lengths'.drop (hlitE + 257)).take (hdistE + 1) =
      ((lengthsF.drop (hlitE + 257)).take (hdistE + 1)).map Int.ofNat := by
    have e1 : (lengths'.drop (hlitE + 257)).take (hdistE + 1) =
        (lengths'.take (hlitE + 257 + (hdistE + 1))).drop (hlitE + 257) := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
    have e2 : (lengthsF.drop (hlitE + 257)).take (hdistE + 1) = lengthsF.drop (hlitE + 257) := by
      apply List.take_of_length_le; simp [lenF]
    rw [e1, take', ← List.map_drop, e2]
  have lenD : ((lengthsF.drop (hlitE + 257)).take (hdistE + 1)).length = hdistE + 1 := by
    simp [lenF]
  -- lengths[256]
  have at256 : lengths'.getD 256 0 = ((lengthsF.take (hlitE + 257)).getD 256 0 : Int) := by
    have e1 : lengths'.getD 256 0 = (lengths'.take (hlitE + 257)).getD 256 0 := by
      simp [List.getD_eq_getElem?_getD]
    rw [e1, takeL]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (List.take (hlitE + 257) lengthsF)[256]? <;> rfl
  have small256 : (lengthsF.take (hlitE + 257)).getD 256 0 ≤ 15 := by
    apply smallL
    have : 256 < (lengthsF.take (hlitE + 257)).length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
    exact List.getElem_mem this
  have rel256 : BV.relation 32 .eq (lenAt lengths' 256) 0 = false := by
    unfold lenAt
    rw [dtf_rel_eq32, dtf_norm_eqw, at256]
    simp only [decide_eq_false_iff_not]
    omega
  -- the two trees
  obtain ⟨rL, lt', builtL⟩ := dtf_buildTreeM_some (t := cltree) smallL (by omega)
  obtain ⟨okLr, shapeL⟩ := buildTreeM_shape cltSized smallL (by omega) builtL
  have rLok : rL = TINF_OK := okLr.mpr okL
  subst rLok
  obtain ⟨shapeL, maxL⟩ := shapeL rfl
  obtain ⟨rD, dt', builtD⟩ :=
    dtf_buildTreeM_some (t := treeOf contents (e.d + Data.dtree)) smallD (by omega)
  obtain ⟨okDr, shapeD⟩ := buildTreeM_shape dtSized smallD (by omega) builtD
  have rDok : rD = TINF_OK := okDr.mpr okD
  subst rDok
  obtain ⟨shapeD, maxD⟩ := shapeD rfl
  rw [lenL] at builtL
  rw [lenD] at builtD
  refine ⟨h2, lt', dt', ?_, reader2, bitsF, ?_⟩
  · unfold decodeTreesM
    rw [head]
    simp only
    rw [limitIs] at loop ⊢
    rw [loop]
    simp only [decodeTreesTailM, rel256, Int.toNat_natCast, takeL, dropD, builtL, builtD]
    simp
  · obtain ⟨s, hs⟩ := dtf_exists_nz numD
    have hsD := dtf_le_maxSymOf hs
    refine ⟨shapeL, okL, smallL, by omega, fun s _ nz => maxL ▸ dtf_le_maxSymOf nz,
      shapeD, okD, smallD, by omega, fun s _ nz => maxD ▸ dtf_le_maxSymOf nz, ?_⟩
    rw [maxD]
    omega

end Meaning_DecodeTreesFormat_
export Meaning_DecodeTreesFormat_ (decodeTrees_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FixedBlockTrees_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem fixed_blockTrees {old : Huff} (sized : old.WellSized) :
    BlockTrees fixedLtree (fixedDtree old) ZlibFormat.fixedLiteralLengths
      ZlibFormat.fixedDistanceLengths := by
  have hmL : fixedLtree.maxSymValue = 285 := by decide +kernel
  have hmD : (fixedDtree old).maxSymValue = 29 := by
    simp [Huff.maxSymValue, fixedDtree]; decide +kernel
  have nL : numCodes ZlibFormat.fixedLiteralLengths = 288 := by decide +kernel
  have nD : numCodes ZlibFormat.fixedDistanceLengths = 32 := by decide +kernel
  have cL : ∀ l, l < 16 → fixedLtree.count l = (countOf ZlibFormat.fixedLiteralLengths l : Int) := by
    decide +kernel
  have cD : ∀ l, l < 16 → (fixedDtree old).count l = (countOf ZlibFormat.fixedDistanceLengths l : Int) := by
    intro l hl
    simp only [Huff.count, fixedDtree]
    revert l; decide +kernel
  have sL : ∀ j, j < 288 → fixedLtree.symbol j = ((sortedSyms ZlibFormat.fixedLiteralLengths).getD j 0 : Int) := by
    decide +kernel
  have sD : ∀ j, j < 32 → (fixedDtree old).symbol j = ((sortedSyms ZlibFormat.fixedDistanceLengths).getD j 0 : Int) := by
    have : ∀ j, j < 32 → BV.norm 16 (((List.range 32).map (fun (i : Nat) => (i : Int))).getD j 0) = ((sortedSyms ZlibFormat.fixedDistanceLengths).getD j 0 : Int) := by
      decide +kernel
    intro j hj
    simp only [Huff.symbol, fixedDtree]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj),
      ← List.getD_eq_getElem?_getD]
    exact this j hj
  have bL : BuildOk ZlibFormat.fixedLiteralLengths := ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have bD : BuildOk ZlibFormat.fixedDistanceLengths := ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨⟨fun l h1 h2 => ?_, fun j hj => ?_⟩, bL, by decide +kernel, by decide +kernel, fun s _ _ => ?_,
    ⟨fun l h1 h2 => ?_, fun j hj => ?_⟩, bD, by decide +kernel, by decide +kernel, fun s hs _ => ?_, ?_⟩
  · rw [nL, cL l (by omega)]; simp
  · rw [nL] at hj; exact sL j hj
  · rw [hmL]; omega
  · rw [nD, cD l (by omega)]; simp
  · rw [nD] at hj; exact sD j hj
  · rw [hmD]; omega
  · rw [hmD]; decide

end Meaning_FixedBlockTrees_
export Meaning_FixedBlockTrees_ (fixed_blockTrees)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ReadLe16MEq_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- Two bytes `a`, `b` assemble, through the 32-bit `|` and `<<`, to `a + 256 * b`. -/
theorem le16_of_bytes (a b : Nat) (ha : a < 256) (hb : b < 256) :
    BV.binaryTotal 32 .or (BV.norm 8 (a : Int))
      (BV.binaryTotal 32 .shl (BV.norm 8 (b : Int)) 8) = (a : Int) + 256 * (b : Int) := by
  rw [TinfP.norm_of_range (Int.natCast_nonneg _) (by simp only [Int.reducePow]; omega),
    TinfP.norm_of_range (w := 8) (Int.natCast_nonneg _) (by simp only [Int.reducePow]; omega)]
  have hs : BV.binaryTotal 32 .shl (b : Int) 8 = (b : Int) * 2 ^ 8 := by
    rw [TinfP.bv_shl]; simp only [Int.reducePow, Int.reduceMod, Int.reduceToNat]; omega
  rw [hs, TinfP.bv_or_disjoint' (Int.natCast_nonneg _) (by simp only [Int.reducePow]; omega)
    (Int.natCast_nonneg _) (by simp only [Int.reducePow]; omega)]
  omega

theorem readLe16M_eq {contents : List Int} {p : Int}
    (bytes : ∀ i : Int, 0 ≤ i → i < 2 → 0 ≤ cell contents (p + i) ∧ cell contents (p + i) < 256) :
    readLe16M contents p = cell contents p + 256 * cell contents (p + 1) := by
  obtain ⟨h0, h0'⟩ := bytes 0 (by omega) (by omega)
  obtain ⟨h1, h1'⟩ := bytes 1 (by omega) (by omega)
  rw [Int.add_zero] at h0 h0'
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le h1
  unfold readLe16M
  rw [ha, hb]
  exact le16_of_bytes a b (by omega) (by omega)

end Meaning_ReadLe16MEq_
export Meaning_ReadLe16MEq_ (readLe16M_eq)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_UncompressedFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem vbit_byte {src : List Int} {j i : Nat} (inside : j < src.length) (small : i < 8) :
    vbit src (8 * j + i) = (src.getD j 0).toNat / 2 ^ i % 2 := by
  unfold vbit
  rw [if_pos (by omega), show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

theorem vbitsVal_byte {src : List Int} {j : Nat} (bytes : ByteString src)
    (inside : j < src.length) : vbitsVal src (8 * j) 8 = (src.getD j 0).toNat := by
  have hx : (src.getD j 0).toNat < 256 := by
    have := bytes (src.getD j 0) (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside])
    omega
  unfold vbitsVal
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.map_append, List.sum_cons, List.sum_nil, List.sum_append]
  rw [show 8 * j = 8 * j + 0 by omega]
  simp only [Nat.add_assoc, Nat.zero_add]
  rw [vbit_byte inside (by omega), vbit_byte inside (by omega), vbit_byte inside (by omega),
    vbit_byte inside (by omega), vbit_byte inside (by omega), vbit_byte inside (by omega),
    vbit_byte inside (by omega), vbit_byte inside (by omega)]
  generalize (src.getD j 0).toNat = x at hx ⊢
  simp only [Nat.pow_zero, Nat.pow_succ, Nat.one_mul, Nat.div_one, Nat.mul_one]
  omega

theorem sum_map_two_mul (g : Nat → Nat) (l : List Nat) :
    (l.map fun i => 2 * g i).sum = 2 * (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem vbitsVal_succ (src : List Int) (pos n : Nat) :
    vbitsVal src pos (n + 1) = vbit src pos + 2 * vbitsVal src (pos + 1) n := by
  unfold vbitsVal
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  congr 1
  rw [← sum_map_two_mul]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.pow_succ]
  rw [show pos + (i + 1) = pos + 1 + i by omega, Nat.mul_comm (2 ^ i) 2, Nat.mul_left_comm]

theorem vbitsVal_add (src : List Int) (m n : Nat) :
    ∀ pos, vbitsVal src pos (m + n) = vbitsVal src pos m + 2 ^ m * vbitsVal src (pos + m) n := by
  induction m with
  | zero => intro pos; simp [vbitsVal]
  | succ m ih =>
    intro pos
    rw [show m + 1 + n = (m + n) + 1 by omega, vbitsVal_succ, ih, vbitsVal_succ,
      show pos + 1 + m = pos + (m + 1) by omega, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_assoc]
    congr 2
    rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]

/-- `ZlibFormat`'s `readBits` reads the source's bit stream (a local copy of the
`ReadBits` auxiliary lemma, with the length claim weakened at `n = 0`). -/
theorem readBits_src {src : List Int} {bits : List Nat} {pos n v : Nat}
    {r : ZlibFormat.Reader}
    (agree : BitsAgree src bits)
    (read : ZlibFormat.Reader.readBits n ⟨bits, pos⟩ = some (v, r)) :
    r = ⟨bits, pos + n⟩ ∧ v = vbitsVal src pos n ∧ (n = 0 ∨ pos + n ≤ bits.length) := by
  induction n generalizing pos v r with
  | zero =>
    simp [ZlibFormat.Reader.readBits] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨rfl, by simp [vbitsVal], Or.inl rfl⟩
  | succ n ih =>
    simp only [ZlibFormat.Reader.readBits, ZlibFormat.Reader.readBit] at read
    cases hb : bits[pos]? with
    | none => simp [hb] at read
    | some b =>
      have hpos : pos < bits.length := by
        rcases List.getElem?_eq_some_iff.mp hb with ⟨h, _⟩; exact h
      have hbv : b = vbit src pos := by
        rw [← agree.2 pos hpos]
        simp [List.getD, hb]
      by_cases hle : b ≤ 1
      · cases hr : ZlibFormat.Reader.readBits n ⟨bits, pos + 1⟩ with
        | none => simp [hb, hr, guard, hle] at read
        | some p =>
          obtain ⟨high, final⟩ := p
          obtain ⟨h1, h2, h3⟩ := ih hr
          simp [hb, hr, guard, hle] at read
          obtain ⟨rfl, rfl⟩ := read
          refine ⟨by rw [h1]; simp only [Nat.add_assoc, Nat.add_comm 1 n], ?_, Or.inr ?_⟩
          · rw [vbitsVal_succ, hbv, h2]
          · rcases h3 with h3 | h3
            · subst h3; omega
            · omega
      · simp [hb, guard, hle, failure] at read

/-- Two bytes read as a 16-bit field. -/
theorem readBits16_src {src : List Int} {bits : List Nat} {k v : Nat}
    {r : ZlibFormat.Reader} (agree : BitsAgree src bits) (bytes : ByteString src)
    (read : ZlibFormat.Reader.readBits 16 ⟨bits, 8 * k⟩ = some (v, r)) :
    r = ⟨bits, 8 * (k + 2)⟩ ∧ k + 2 ≤ src.length ∧
      v = (src.getD k 0).toNat + 256 * (src.getD (k + 1) 0).toNat := by
  obtain ⟨hr, hv, hlen⟩ := readBits_src agree read
  have room : k + 2 ≤ src.length := by have := agree.1; omega
  refine ⟨by rw [hr, show 8 * k + 16 = 8 * (k + 2) by omega], room, ?_⟩
  rw [hv, show (16 : Nat) = 8 + 8 from rfl, vbitsVal_add, vbitsVal_byte bytes (by omega),
    show 8 * k + 8 = 8 * (k + 1) by omega, vbitsVal_byte bytes (by omega)]

/-- `ZlibFormat`'s `readBytes` reads the source's bytes. -/
theorem readBytes_src {src : List Int} {bits : List Nat} (agree : BitsAgree src bits)
    (bytes : ByteString src) :
    ∀ (n k : Nat) (bs : List Nat) (r : ZlibFormat.Reader),
      ZlibFormat.Reader.readBytes n ⟨bits, 8 * k⟩ = some (bs, r) →
      r = ⟨bits, 8 * (k + n)⟩ ∧ bs.length = n ∧ (n = 0 ∨ k + n ≤ src.length) ∧
        ∀ i, i < n → bs.getD i 0 = (src.getD (k + i) 0).toNat := by
  intro n
  induction n with
  | zero =>
    intro k bs r read
    simp [ZlibFormat.Reader.readBytes] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨rfl, rfl, Or.inl rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro k bs r read
    simp only [ZlibFormat.Reader.readBytes] at read
    cases hb : ZlibFormat.Reader.readBits 8 ⟨bits, 8 * k⟩ with
    | none => simp [hb] at read
    | some p =>
      obtain ⟨byte, next⟩ := p
      obtain ⟨hn, hv, hlen⟩ := readBits_src agree hb
      have room : k + 1 ≤ src.length := by have := agree.1; omega
      rw [hn, show 8 * k + 8 = 8 * (k + 1) by omega] at hb
      cases hr : ZlibFormat.Reader.readBytes n ⟨bits, 8 * (k + 1)⟩ with
      | none => simp [hb, hr] at read
      | some q =>
        obtain ⟨rest, final⟩ := q
        obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) rest final hr
        simp [hb, hr] at read
        obtain ⟨rfl, rfl⟩ := read
        refine ⟨by rw [h1]; congr 2; omega, by simp [h2], Or.inr (by omega), ?_⟩
        intro i hi
        cases i with
        | zero => simp [hv, vbitsVal_byte bytes (by omega : k < src.length)]
        | succ i =>
          simp only [List.getD_cons_succ]
          rw [h4 i (by omega), show k + 1 + i = k + (i + 1) by omega]

theorem cmp_ok {l c : Nat} (hl : l < 65536) (hc : c < 65536) (x : l ^^^ c = 65535) :
    BV.relation 32 .eq (l : Int) (BV.binaryTotal 32 .and (BV.unary 32 .not (c : Int)) 0xFFFF) = true := by
  have hx : BitVec.ofNat 16 l ^^^ BitVec.ofNat 16 c = BitVec.allOnes 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc, x]
  have hy : BitVec.ofNat 16 l = ~~~ BitVec.ofNat 16 c := by
    rw [← BitVec.allOnes_xor, ← hx, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hv : l = 65535 - c := by
    have := congrArg BitVec.toNat hy
    simp [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc] at this
    omega
  have hand : BV.binaryTotal 32 .and (BV.unary 32 .not (c : Int)) 0xFFFF =
      BV.unary 32 .not (c : Int) % 2 ^ 16 := by
    unfold BV.binaryTotal; rw [show (0xFFFF : Int) = 2 ^ 16 - 1 by rfl, LHL.Lib.bvBinop_and_mask (by omega)]
  rw [hand, TinfP.bv_not, TinfP.bv_eq]
  simp only [Int.reducePow, decide_eq_true_eq]
  omega

theorem cell_slice {c : List Int} {base len : Int} {i : Nat} (nonneg : 0 ≤ base)
    (inside : (i : Int) < len) : (slice c base len).getD i 0 = cell c (base + i) := by
  unfold slice cell
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), show (base + i).toNat = base.toNat + i by omega]

theorem slice_append (c : List Int) {base m n : Int} (nonneg : 0 ≤ base) (hm : 0 ≤ m)
    (hn : 0 ≤ n) : slice c base (m + n) = slice c base m ++ slice c (base + m) n := by
  unfold slice
  rw [show (m + n).toNat = m.toNat + n.toNat by omega, List.take_add, List.drop_drop,
    show (base + m).toNat = base.toNat + m.toNat by omega]

theorem norm8_byte {x : Int} (lo : 0 ≤ x) (hi : x < 256) : BV.norm 8 x = x := by
  bv_omega

theorem uncompressed_format {e : InflateEnv} {contents : List Int} {pos : Nat} {out : List Int}
    {bits : List Nat} {outF : List Nat} {rF : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (agree : BitsAgree e.src bits)
    (format : ZlibFormat.decodeStored ⟨bits, pos⟩ (out.map Int.toNat) = some (outF, rF)) :
    ((uncompressedM contents e.d).1 = TINF_OK ∧
        Tracks e (uncompressedM contents e.d).2 rF.pos (outF.map Int.ofNat)) ∨
      ((uncompressedM contents e.d).1 = TINF_BUF_ERROR ∧ e.cap < outF.length) := by
  have ff : (0 : Int) < StaticMemory.firstFree := by decide
  obtain ⟨srcBytes, capNonneg, capLt, ffSrc, srcBelow, ffDest, destBelow, disj, dFits, srcSlice,
    _, hdrStart⟩ := env
  obtain ⟨lenEq, ⟨seEq, _, dsEq, deEq, _, sane⟩, frame⟩ := framed
  obtain ⟨⟨seR, bc0, bc7, bcMod, srcPos, ovf, tagR⟩, outBytes, destEq, outSlice⟩ := tracks
  have d0 : (hdrOf e.start e.d).dest = e.destBase := by rw [hdrStart]
  have se0 : (hdrOf e.start e.d).sourceEnd = e.srcBase + e.src.length := by rw [hdrStart]
  have ds0 : (hdrOf e.start e.d).destStart = e.destBase := by rw [hdrStart]
  have de0 : (hdrOf e.start e.d).destEnd = e.destBase + e.cap := by rw [hdrStart]
  obtain ⟨_, _, _, _, destLe⟩ := sane
  unfold Disjoint at disj
  have srcCell : ∀ i : Nat, i < e.src.length → cell contents (e.srcBase + i) = e.src.getD i 0 := by
    intro i hi
    rw [frame (e.srcBase + i) (by omega) (by omega) (by omega), ← cell_slice (len := (e.src.length : Int)) (by omega) (by omega),
      srcSlice]
  generalize hb : (hdrOf contents e.d).bitcount.toNat = b at bcMod srcPos ovf tagR
  have bLe : b ≤ 7 := by omega
  obtain ⟨k, hk⟩ : ∃ k, pos + b = 8 * k := ⟨(pos + b) / 8, by omega⟩
  rw [hk, show 8 * k / 8 = k by omega] at srcPos ovf
  have align : pos + (8 - pos % 8) % 8 = 8 * k := by omega
  unfold ZlibFormat.decodeStored at format
  simp only [ZlibFormat.Reader.alignByte, align] at format
  cases h1 : ZlibFormat.Reader.readBits 16 ⟨bits, 8 * k⟩ with
  | none => simp [h1] at format
  | some p1 =>
  obtain ⟨lv, r1⟩ := p1
  obtain ⟨rfl, room1, lvEq⟩ := readBits16_src agree srcBytes h1
  cases h2 : ZlibFormat.Reader.readBits 16 ⟨bits, 8 * (k + 2)⟩ with
  | none => simp [h1, h2] at format
  | some p2 =>
  obtain ⟨cv, r2⟩ := p2
  obtain ⟨rfl, room2, cvEq⟩ := readBits16_src agree srcBytes h2
  cases h3 : ZlibFormat.Reader.readBytes lv ⟨bits, 8 * (k + 2 + 2)⟩ with
  | none => simp [h1, h2, h3] at format
  | some p3 =>
  obtain ⟨bs, r3⟩ := p3
  obtain ⟨rfl, bsLen, room3, bsEq⟩ := readBytes_src agree srcBytes lv (k + 2 + 2) bs r3 h3
  simp [h1, h2, h3, guard] at format
  have hx : lv ^^^ cv = 65535 :=
    Decidable.byContradiction fun hx => by simp [hx, failure] at format
  simp [hx] at format
  obtain ⟨rfl, rfl⟩ := format
  have srcAt : ∀ i : Nat, i < e.src.length →
      cell contents (e.srcBase + i) = ((e.src.getD i 0).toNat : Int) ∧
        0 ≤ cell contents (e.srcBase + i) ∧ cell contents (e.srcBase + i) < 256 := by
    intro i hi
    have mem := srcBytes (e.src.getD i 0)
      (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    rw [srcCell i hi]
    omega
  have source : (hdrOf contents e.d).source = e.srcBase + k := by rw [srcPos]; omega
  have ovf0 : (hdrOf contents e.d).overflow = 0 := by rw [ovf, if_neg (by omega)]
  have le16 : ∀ j : Nat, j + 2 ≤ e.src.length → readLe16M contents (e.srcBase + j) =
      (((e.src.getD j 0).toNat + 256 * (e.src.getD (j + 1) 0).toNat : Nat) : Int) := by
    intro j hj
    have a0 := srcAt j (by omega)
    have a1 := srcAt (j + 1) (by omega)
    rw [readLe16M_eq]
    · rw [a0.1, show e.srcBase + (j : Int) + 1 = e.srcBase + ((j + 1 : Nat) : Int) by omega, a1.1]
      omega
    · intro i i0 i2
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [Int.add_zero]; exact a0.2
      · rw [show e.srcBase + (j : Int) + 1 = e.srcBase + ((j + 1 : Nat) : Int) by omega]; exact a1.2
  have hL : readLe16M contents (hdrOf contents e.d).source = (lv : Int) := by
    rw [source, le16 k (by omega), lvEq]
  have hC : readLe16M contents ((hdrOf contents e.d).source + 2) = (cv : Int) := by
    rw [source, show e.srcBase + (k : Int) + 2 = e.srcBase + ((k + 2 : Nat) : Int) by omega,
      le16 (k + 2) (by omega), cvEq]
  have lvLt : lv < 65536 := by
    have := (srcAt k (by omega)).2; have := (srcAt (k + 1) (by omega)).2
    have := (srcAt k (by omega)).1; have := (srcAt (k + 1) (by omega)).1
    omega
  have cvLt : cv < 65536 := by
    have := (srcAt (k + 2) (by omega)).2; have := (srcAt (k + 2 + 1) (by omega)).2
    have := (srcAt (k + 2) (by omega)).1; have := (srcAt (k + 2 + 1) (by omega)).1
    omega
  have rel := cmp_ok lvLt cvLt hx
  unfold uncompressedM
  simp only [hL, hC, rel, Bool.not_true]
  rw [if_neg (show ¬ ((hdrOf contents e.d).sourceEnd - (hdrOf contents e.d).source < 4) by omega),
    if_neg Bool.false_ne_true,
    if_neg (show ¬ ((hdrOf contents e.d).sourceEnd - ((hdrOf contents e.d).source + 4) < (lv : Int))
      by omega)]
  by_cases hbuf : (hdrOf contents e.d).destEnd - (hdrOf contents e.d).dest < (lv : Int)
  · rw [if_pos hbuf]
    right
    refine ⟨rfl, ?_⟩
    simp only [List.length_append, List.length_map, bsLen]
    omega
  rw [if_neg hbuf]
  left
  refine ⟨rfl, ?_⟩
  simp only []
  have dNonneg : 0 ≤ e.d := by omega
  have destNonneg : 0 ≤ (hdrOf contents e.d).dest := by omega
  have dataLen : Data.size = 618 := rfl
  have hc : hdrCells = 8 := rfl
  generalize hcells : List.map (BV.norm 8) (slice contents ((hdrOf contents e.d).source + 4) lv)
    = cells
  have cellsEq : cells = bs.map Int.ofNat := by
    rw [← hcells]
    apply List.ext_getElem
    · simp only [List.length_map, slice, List.length_take, List.length_drop, bsLen]
      omega
    · intro i h1 h2
      have hi : i < lv := by rw [← bsLen]; simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_eq_getD 0,
        cell_slice (by omega) (by omega), List.getElem_eq_getD 0, bsEq i hi, source,
        show e.srcBase + (k : Int) + 4 + (i : Int) = e.srcBase + ((k + 2 + 2 + i : Nat) : Int) by omega]
      have := srcAt (k + 2 + 2 + i) (by omega)
      rw [norm8_byte this.2.1 this.2.2, this.1]
      rfl
  have cellsLen : cells.length = lv := by rw [cellsEq, List.length_map, bsLen]
  have wfits : (hdrOf contents e.d).dest.toNat + cells.length ≤ contents.length := by omega
  have copiedLen := Support.writeBlock_length destNonneg wfits
  rw [Tracks, Support.hdrOf_putHdr dNonneg (by omega)]
  have outMap : List.map Int.ofNat (List.map Int.toNat out ++ bs) = out ++ bs.map Int.ofNat := by
    have same : List.map (Int.ofNat ∘ Int.toNat) out = out := by
      calc List.map (Int.ofNat ∘ Int.toNat) out = List.map id out :=
            List.map_congr_left (fun v hv => Int.toNat_of_nonneg (outBytes v hv).1)
        _ = out := List.map_id out
    rw [List.map_append, List.map_map, same]
  rw [outMap]
  have bsLen' : (bs.map Int.ofNat).length = lv := by rw [List.length_map, bsLen]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ReaderAt
    simp only [Int.toNat_zero, Nat.add_zero]
    refine ⟨by omega, Int.le_refl 0, by decide, by omega, by omega, ?_, by simp [vbitsVal]⟩
    rw [ovf0, if_neg (by omega)]
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact outBytes v hv
    · rw [← cellsEq, ← hcells] at hv
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      have := TinfP.norm_lt 8 x
      have := TinfP.norm_nonneg 8 x
      simp only [Int.reducePow] at *
      omega
  · simp only [List.length_append, bsLen']
    omega
  · simp only [List.length_append, bsLen']
    rw [Int.natCast_add]
    unfold putHdr
    rw [Support.slice_writeBlock_apart dNonneg (by simp [Hdr.cells]; omega) (by omega)
        (by simp [Hdr.cells, Disjoint]; omega),
      slice_append _ (by omega) (by omega) (by omega),
      Support.slice_writeBlock_apart destNonneg wfits (by omega) (by unfold Disjoint; omega),
      outSlice, ← destEq, show (lv : Int) = (cells.length : Int) by rw [cellsLen],
      Support.slice_writeBlock_self destNonneg wfits, cellsEq]

end Meaning_UncompressedFormat_
export Meaning_UncompressedFormat_ (uncompressed_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockOfFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

open LHL.Task.TinfP.Support LHL.Task.TinfP.Facts

theorem tree_cells_length {tree : Huff} (sized : tree.WellSized) :
    tree.cells.length = 305 := by
  obtain ⟨h1, h2⟩ := sized
  simp [Huff.cells, h1, h2]

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem advance_of_frame {d : Int} {c c' : List Int} (sane : HdrSane (hdrOf c d))
    (len : c'.length = c.length) (hdr : hdrOf c' d = hdrOf c d)
    (below : ∀ a : Int, 0 ≤ a → a < d → cell c' a = cell c a) : Advance d c c' := by
  refine ⟨len, ?_, fun a ha hb _ => below a ha hb⟩
  rw [hdr]; exact hdrAdvance_refl sane

theorem putTree_frame {c : List Int} {t d : Int} {tree : Huff} (nonneg : 0 ≤ d)
    (above : d + hdrCells ≤ t) (fits : t + Tree.size ≤ c.length) (sized : tree.WellSized) :
    (putTree c t tree).length = c.length ∧ hdrOf (putTree c t tree) d = hdrOf c d ∧
      ∀ a : Int, 0 ≤ a → a < t → cell (putTree c t tree) a = cell c a := by
  have hl := tree_cells_length sized
  have hc : hdrCells = 8 := rfl
  have hs : Tree.size = 305 := rfl
  have tnn : 0 ≤ t := by omega
  have fitsN : t.toNat + tree.cells.length ≤ c.length := by omega
  refine ⟨writeBlock_length tnn fitsN, ?_, ?_⟩
  · unfold hdrOf putTree
    congr 1
    exact slice_writeBlock_apart (start := d) (length := hdrCells) tnn fitsN nonneg (by unfold Disjoint; omega)
  · intro a ha hb
    exact cell_writeBlock_outside tnn fitsN ha (Or.inl hb)

/-- The destination below `d` unchanged, the reader moved: still tracking `out`. -/
theorem tracks_of_frame {e : InflateEnv} {c c' : List Int} {pos pos' : Nat}
    {out : List Int} (tracks : Tracks e c pos out)
    (reader : ReaderAt e.srcBase e.src (hdrOf c' e.d) pos')
    (dest : (hdrOf c' e.d).dest = (hdrOf c e.d).dest)
    (destNonneg : 0 ≤ e.destBase) (below : e.destBase + out.length ≤ e.d)
    (cells : ∀ a : Int, 0 ≤ a → a < e.d → cell c' a = cell c a) (len : c'.length = c.length) :
    Tracks e c' pos' out := by
  refine ⟨reader, tracks.2.1, dest.trans tracks.2.2.1, ?_⟩
  have ag : AgreeBelow c' c e.d := ⟨len, fun a ha => by
    have := cells a (by omega) ha
    simpa [cell] using this⟩
  rw [(agreeBelow_slice ag destNonneg below).1]
  exact tracks.2.2.2

theorem blockOf_format {e : InflateEnv} {contents final : List Int} {btype result : Int}
    {blockType pos : Nat} {out : List Int} {bits : List Nat} {outF : List Nat}
    {rF : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (agree : BitsAgree e.src bits) (typeIs : btype = (blockType : Int)) (typeSmall : blockType < 4)
    (run : BlockOfM e.d btype contents result final)
    (format : formatBlockOf blockType ⟨bits, pos⟩ (out.map Int.toNat) = some (outF, rF)) :
    (result = TINF_OK ∧ Tracks e final rF.pos (outF.map Int.ofNat)) ∨
      (result = TINF_BUF_ERROR ∧ e.cap < outF.length) := by
  obtain ⟨_, _, _, ff, srcD, ffDest, destD, _, fitsStart, _, _, hdr0⟩ := id env
  have ffNonneg : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have hc : hdrCells = 8 := rfl
  have hs : Data.size = 618 := rfl
  have hts : Tree.size = 305 := rfl
  have hlt : Data.ltree = 8 := rfl
  have hdt : Data.dtree = 313 := rfl
  have nonneg : 0 ≤ e.d := by omega
  have destNonneg : 0 ≤ e.destBase := by omega
  obtain ⟨flen, fadv, _⟩ := id framed
  have fits : e.d + Data.size ≤ contents.length := by omega
  have sane : HdrSane (hdrOf contents e.d) := fadv.2.2.2.2.2
  have below : e.destBase + out.length ≤ e.d := by
    have h1 := fadv.2.2.2.1
    have h2 := sane.2.2.2.2
    rw [hdr0] at h1
    simp only at h1
    have h3 := tracks.2.2.1
    omega
  have oldLt : (treeOf contents (e.d + Data.ltree)).WellSized :=
    (putTree_treeOf (by omega) (by omega)).2
  have oldDt : (treeOf contents (e.d + Data.dtree)).WellSized :=
    (putTree_treeOf (by omega) (by omega)).2
  subst typeIs
  unfold BlockOfM at run
  unfold formatBlockOf at format
  obtain _ | _ | _ | _ | n := blockType
  · -- stored
    simp only [show BV.relation 32 .eq ((0 : Nat) : Int) 0 = true by decide, ↓reduceIte] at run
    simp only [↓reduceIte] at format
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj run
    exact uncompressed_format env framed tracks agree format
  · -- fixed
    simp only [show BV.relation 32 .eq (((0 + 1 : Nat)) : Int) 0 = false by decide,
      show BV.relation 32 .eq (((0 + 1 : Nat)) : Int) 1 = true by decide, Bool.false_eq_true,
      ↓reduceIte] at run
    simp only [show (0 + 1 : Nat) ≠ 0 by decide, ↓reduceIte] at format
    obtain ⟨-, fl, fd⟩ := fixedTrees_ok
    obtain ⟨-, fdSized⟩ := fd _ oldDt
    dsimp only [FixedRun] at run
    obtain ⟨l1, h1', b1⟩ := putTree_frame (c := contents) (t := e.d + Data.ltree) nonneg (by omega)
      (by omega) fl
    obtain ⟨l2, h2', b2⟩ := putTree_frame (c := putTree contents (e.d + Data.ltree) fixedLtree)
      (t := e.d + Data.dtree) nonneg (by omega) (by omega) fdSized
    have trees := fixed_blockTrees oldDt
    generalize hc' : putTree (putTree contents (e.d + Data.ltree) fixedLtree) (e.d + Data.dtree)
      (fixedDtree (treeOf contents (e.d + Data.dtree))) = c' at run l2 h2' b2 trees
    have hdr : hdrOf c' e.d = hdrOf contents e.d := h2'.trans h1'
    have len : c'.length = contents.length := l2.trans l1
    have cells : ∀ a : Int, 0 ≤ a → a < e.d → cell c' a = cell contents a :=
      fun a ha hb => (b2 a ha (by omega)).trans (b1 a ha (by omega))
    have adv1 : Advance e.d contents c' := advance_of_frame sane len hdr cells
    have tracks' : Tracks e c' pos out :=
      tracks_of_frame tracks (hdr ▸ tracks.1) (by rw [hdr]) destNonneg below cells len
    exact blockRun_format env (advance_trans framed adv1) tracks' trees agree run format
  · -- dynamic
    simp only [show BV.relation 32 .eq (((0 + 1 + 1 : Nat)) : Int) 0 = false by decide,
      show BV.relation 32 .eq (((0 + 1 + 1 : Nat)) : Int) 1 = false by decide,
      show BV.relation 32 .eq (((0 + 1 + 1 : Nat)) : Int) 2 = true by decide, Bool.false_eq_true,
      ↓reduceIte] at run
    simp only [show (0 + 1 + 1 : Nat) ≠ 0 by decide, show (0 + 1 + 1 : Nat) ≠ 1 by decide,
      ↓reduceIte] at format
    rcases hr : ZlibFormat.readDynamicTrees ⟨bits, pos⟩ with _ | ⟨Llit, Ldist, rT⟩
    · rw [hr] at format; simp at format
    rw [hr] at format
    simp only [Option.bind_eq_bind, Option.bind_some] at format
    obtain ⟨h', lt', dt', dec', readerT, bitsT, trees⟩ :=
      decodeTrees_format env framed tracks.1 agree hr
    obtain ⟨tb, tp⟩ := rT
    simp only at bitsT readerT
    subst bitsT
    obtain ⟨code, h, lt, dt, middle, dec, agreeM, _, ok⟩ := run
    rw [dec'] at dec
    simp only [Option.some.injEq, Prod.mk.injEq] at dec
    obtain ⟨hcode, rfl, rfl, rfl⟩ := dec
    obtain ⟨ha, hdest, -, ltS, dtS, -⟩ := decodeTreesM_facts sane oldLt oldDt dec'
    have br := ok hcode.symm
    have hSane : HdrSane h' := ha.2.2.2.2.2
    have pl : (putHdr contents e.d h').length = contents.length :=
      writeBlock_length nonneg (by simp [Hdr.cells]; omega)
    have ph : hdrOf (putHdr contents e.d h') e.d = h' := hdrOf_putHdr nonneg (by omega)
    obtain ⟨l1, h1', b1⟩ := putTree_frame (c := putHdr contents e.d h') (t := e.d + Data.ltree)
      nonneg (by omega) (by omega) ltS
    obtain ⟨l2, h2', b2⟩ := putTree_frame
      (c := putTree (putHdr contents e.d h') (e.d + Data.ltree) lt')
      (t := e.d + Data.dtree) nonneg (by omega) (by omega) dtS
    generalize hm : putTree (putTree (putHdr contents e.d h') (e.d + Data.ltree) lt')
      (e.d + Data.dtree) dt' = m at agreeM l2 h2' b2
    have hdrM : hdrOf m e.d = h' := h2'.trans (h1'.trans ph)
    have lenM : m.length = contents.length := l2.trans (l1.trans pl)
    have cellsM : ∀ a : Int, 0 ≤ a → a < e.d → cell m a = cell contents a := by
      intro a an ab
      rw [b2 a an (by omega), b1 a an (by omega)]
      exact cell_writeBlock_outside nonneg (by simp [Hdr.cells]; omega) an (Or.inl ab)
    obtain ⟨sl, cl⟩ := agreeBelow_slice agreeM nonneg (base := e.d) (length := hdrCells)
      (by omega)
    have hdrMid : hdrOf middle e.d = h' := by
      unfold hdrOf at hdrM ⊢; rw [sl]; exact hdrM
    have lenMid : middle.length = contents.length := agreeM.1.trans lenM
    have cellsMid : ∀ a : Int, 0 ≤ a → a < e.d → cell middle a = cell contents a :=
      fun a an ab => (cl a an (by omega)).trans (cellsM a an ab)
    have advMid : Advance e.d contents middle :=
      ⟨lenMid, hdrMid ▸ ha, fun a an ab _ => cellsMid a an ab⟩
    have tracks' : Tracks e middle tp out :=
      tracks_of_frame tracks (hdrMid ▸ readerT) (by rw [hdrMid, hdest]) destNonneg below
        cellsMid lenMid
    exact blockRun_format env (advance_trans framed advMid) tracks' trees agree br format
  · simp at format
  · omega

end Meaning_BlockOfFormat_
export Meaning_BlockOfFormat_ (blockOf_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlocksRunFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib
open LHL.Task.TinfP.Support LHL.Task.TinfP.Facts

theorem slice_congr {a b : List Int} {base n : Int} (len : a.length = b.length)
    (base0 : 0 ≤ base)
    (same : ∀ i : Nat, (i : Int) < n → cell a (base + i) = cell b (base + i)) :
    slice a base n = slice b base n := by
  unfold slice
  apply List.ext_getElem
  · simp [len]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop] at h1 h2
    have hi : (i : Int) < n := by omega
    have := same i hi
    unfold cell at this
    have e : (base + i).toNat = base.toNat + i := by omega
    rw [e] at this
    simpa [List.getD, List.getElem?_eq_getElem (show base.toNat + i < a.length by omega),
      List.getElem?_eq_getElem (show base.toNat + i < b.length by omega)] using this

theorem firstFree_nonneg : (0 : Int) ≤ StaticMemory.firstFree := by decide

theorem source_kept {e : InflateEnv} {contents : List Int} (env : EnvOk e)
    (framed : Advance e.d e.start contents) :
    slice contents e.srcBase e.src.length = e.src := by
  obtain ⟨_, cap0, _, ffs, srcBelow, ffd, destBelow, apart, _, srcSlice, _, hdr⟩ := env
  obtain ⟨len, ⟨_, _, _, deEq, _, sane⟩, kept⟩ := framed
  rw [hdr] at deEq kept
  obtain ⟨_, _, _, _, dLe⟩ := sane
  have ff := firstFree_nonneg
  unfold Disjoint at apart
  have same : slice contents e.srcBase e.src.length = slice e.start e.srcBase e.src.length :=
    slice_congr len (by omega) fun i hi =>
      kept _ (by omega) (by omega) (by simp only at *; omega)
  rw [same, srcSlice]

theorem getbits_step {e : InflateEnv} {contents c' : List Int} {pos : Nat}
    {out : List Int} {num v : Int} (env : EnvOk e) (framed : Advance e.d e.start contents)
    (tracks : Tracks e contents pos out) (low : 0 ≤ num) (high : num ≤ 25)
    (step : getbitsAt contents e.d num = (v, c')) :
    v = (vbitsVal e.src pos num.toNat : Int) ∧ 0 ≤ v ∧ v < 2 ^ num.toNat ∧
      Advance e.d e.start c' ∧ Tracks e c' (pos + num.toNat) out := by
  have src := source_kept env framed
  simp only [getbitsAt, Prod.mk.injEq] at step
  obtain ⟨hv, hc⟩ := step
  subst hv hc
  obtain ⟨bytes, cap0, _, ffs, srcBelow, ffd, destBelow, _, sizeFits, _, _, hdr⟩ := env
  have ff := firstFree_nonneg
  obtain ⟨reader, bytesOut, destEq, sliceOut⟩ := tracks
  have framed0 := framed
  obtain ⟨len, ⟨_, _, _, deEq, _, sane⟩, _⟩ := framed
  obtain ⟨val, reader', _, d', _⟩ := getbitsM_reader reader bytes src (by omega) low high
  obtain ⟨adv, _, lo, hi⟩ := getbitsM_advance (contents := contents) sane low high
  have hs : Data.size = 618 := rfl
  have hc : hdrCells = 8 := rfl
  have d0 : 0 ≤ e.d := by omega
  have fits : e.d + hdrCells ≤ contents.length := by omega
  have cellsLen : (getbitsM contents (hdrOf contents e.d) num).2.cells.length = 8 := rfl
  have fits' : e.d.toNat + (getbitsM contents (hdrOf contents e.d) num).2.cells.length ≤
      contents.length := by rw [cellsLen]; omega
  have hput := hdrOf_putHdr (h := (getbitsM contents (hdrOf contents e.d) num).2) d0 fits
  rw [hdr] at deEq
  obtain ⟨_, _, _, _, dLe'⟩ := sane
  simp only at deEq
  refine ⟨val, lo, hi, advance_trans framed0
    ⟨?_, ?_, ?_⟩, ?_, bytesOut, ?_, ?_⟩
  · exact writeBlock_length d0 fits'
  · rw [hput]; exact adv
  · intro a a0 ad _
    exact cell_writeBlock_outside d0 fits' a0 (Or.inl ad)
  · rw [hput]; exact reader'
  · rw [hput, d']; exact destEq
  · unfold putHdr
    rw [slice_writeBlock_apart d0 fits' (by omega) (by unfold Disjoint; rw [cellsLen]; omega)]
    exact sliceOut

theorem jp_tail {n f : Nat} {outN outF : List Nat} {rN rF : ZlibFormat.Reader}
    (h : (if f = 1 then pure (outN, rN)
          else if f = 0 then ZlibFormat.decodeBlocks n rN outN else none) = some (outF, rF)) :
    (f = 1 ∧ outF = outN ∧ rF = rN) ∨
      (f = 0 ∧ ZlibFormat.decodeBlocks n rN outN = some (outF, rF)) := by
  by_cases hf1 : f = 1
  · simp only [hf1, if_true, pure, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨hf1, h.1.symm, h.2.symm⟩
  · by_cases hf0 : f = 0
    · simp only [hf0, if_true] at h
      exact Or.inr ⟨hf0, h⟩
    · simp [hf1, hf0] at h

theorem decodeBlocks_succ {n : Nat} {r : ZlibFormat.Reader} {out outF : List Nat}
    {rF : ZlibFormat.Reader} (h : ZlibFormat.decodeBlocks (n + 1) r out = some (outF, rF)) :
    ∃ (f : Nat) (r1 : ZlibFormat.Reader) (t : Nat) (r2 : ZlibFormat.Reader) (outN : List Nat)
      (rN : ZlibFormat.Reader),
      r.readBits 1 = some (f, r1) ∧ r1.readBits 2 = some (t, r2) ∧
        formatBlockOf t r2 out = some (outN, rN) ∧
        ((f = 1 ∧ outF = outN ∧ rF = rN) ∨
          (f = 0 ∧ ZlibFormat.decodeBlocks n rN outN = some (outF, rF))) := by
  rw [ZlibFormat.decodeBlocks] at h
  obtain ⟨⟨f, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨f, r1, t, r2, ?_⟩
  simp only at h
  by_cases t0 : t = 0
  · simp only [t0, if_true] at h
    obtain ⟨⟨outN, rN⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨outN, rN, h1, h2, by simp [formatBlockOf, t0, h3], jp_tail h⟩
  by_cases t1 : t = 1
  · simp only [t1, if_true] at h
    obtain ⟨⟨outN, rN⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨outN, rN, h1, h2, by simp [formatBlockOf, t1, h3], jp_tail h⟩
  by_cases t2 : t = 2
  · simp only [t2, if_true] at h
    obtain ⟨⟨L, D, rT⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨outN, rN⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨outN, rN, h1, h2, by simp [formatBlockOf, t2, h4, h3], jp_tail h⟩
  · simp [t0, t1, t2] at h

theorem formatBlockOf_bits {t : Nat} {r : ZlibFormat.Reader} {out outN : List Nat}
    {rN : ZlibFormat.Reader} (h : formatBlockOf t r out = some (outN, rN)) : rN.bits = r.bits := by
  obtain ⟨comp, stored, -, trees⟩ := format_prefix
  unfold formatBlockOf at h
  by_cases t0 : t = 0
  · simp only [t0, if_true] at h
    exact (stored _ _ _ _ h).2
  by_cases t1 : t = 1
  · simp only [t1, if_true] at h
    exact (comp _ _ _ _ _ _ _ h).2
  by_cases t2 : t = 2
  · simp only [t2, if_true] at h
    obtain ⟨⟨L, D, rT⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    rw [(comp _ _ _ _ _ _ _ h).2, trees _ _ _ _ h4]
  · simp [t0, t1, t2] at h

theorem eq0_small {x : Int} (lo : 0 ≤ x) (hi : x < 2) :
    BV.relation 32 .eq x 0 = decide (x = 0) := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide

/-- The three header bits of a block, read by tinf and by `ZlibFormat`. -/
theorem header {e : InflateEnv} {contents c1 c2 : List Int} {bfinal btype : Int}
    {pos : Nat} {out : List Int} {bits : List Nat} {fuel : Nat} {outF : List Nat}
    {rF : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (agree : BitsAgree e.src bits)
    (g1 : getbitsAt contents e.d 1 = (bfinal, c1)) (g2 : getbitsAt c1 e.d 2 = (btype, c2))
    (format : ZlibFormat.decodeBlocks fuel ⟨bits, pos⟩ (out.map Int.toNat) = some (outF, rF)) :
    ∃ (blockType : Nat) (outN : List Nat) (rN : ZlibFormat.Reader),
      Advance e.d e.start c2 ∧ Tracks e c2 (pos + 3) out ∧ btype = (blockType : Int) ∧
        blockType < 4 ∧ 0 ≤ bfinal ∧ bfinal < 2 ∧
        formatBlockOf blockType ⟨bits, pos + 3⟩ (out.map Int.toNat) = some (outN, rN) ∧
        ((bfinal = 1 ∧ outF = outN ∧ rF = rN) ∨
          (bfinal = 0 ∧ ∃ n, ZlibFormat.decodeBlocks n rN outN = some (outF, rF))) := by
  cases fuel with
  | zero => simp [ZlibFormat.decodeBlocks] at format
  | succ n =>
    obtain ⟨f, r1, t, r2, outN, rN, h1, h2, h3, tail⟩ := decodeBlocks_succ format
    obtain ⟨r1Eq, fEq, -⟩ := readBits_vbits agree h1
    subst r1Eq
    obtain ⟨r2Eq, tEq, -⟩ := readBits_vbits agree h2
    subst r2Eq
    obtain ⟨v1, lo1, hi1, adv1, tr1⟩ := getbits_step env framed tracks (by decide) (by decide) g1
    obtain ⟨v2, lo2, hi2, adv2, tr2⟩ := getbits_step env adv1 tr1 (by decide) (by decide) g2
    have one : (1 : Int).toNat = 1 := rfl
    have two : (2 : Int).toNat = 2 := rfl
    rw [one] at v1 hi1 tr1
    rw [two] at v2 hi2 tr2
    rw [one] at v2 tr2
    have bf : bfinal = (f : Int) := by rw [v1, fEq]
    have bt : btype = (t : Int) := by rw [v2, tEq]
    refine ⟨t, outN, rN, adv2, by simpa [Nat.add_assoc] using tr2, bt, by omega, lo1,
      by simpa using hi1, by simpa [Nat.add_assoc] using h3, ?_⟩
    rcases tail with ⟨f1, o, r⟩ | ⟨f0, rest⟩
    · exact Or.inl ⟨by omega, o, r⟩
    · exact Or.inr ⟨by omega, n, rest⟩

theorem blocksRun_format {e : InflateEnv} {contents final : List Int} {result : Int} {pos : Nat}
    {out : List Int} {bits : List Nat} {fuel : Nat} {outF : List Nat} {rF : ZlibFormat.Reader}
    (env : EnvOk e) (framed : Advance e.d e.start contents) (tracks : Tracks e contents pos out)
    (agree : BitsAgree e.src bits) (run : BlocksRun e.d contents result final)
    (format : ZlibFormat.decodeBlocks fuel ⟨bits, pos⟩ (out.map Int.toNat) = some (outF, rF)) :
    (result = TINF_OK ∧ Tracks e final rF.pos (outF.map Int.ofNat)) ∨
      (result = TINF_BUF_ERROR ∧ e.cap < outF.length) := by
  have ff := firstFree_nonneg
  have okBuf : TINF_OK ≠ TINF_BUF_ERROR := by decide
  induction run generalizing pos out fuel outF rF with
  | stop g1 g2 blk notOk =>
    obtain ⟨t, outN, rN, adv, tr, bt, small, -, -, fmt, tail⟩ :=
      header env framed tracks agree g1 g2 format
    rcases blockOf_format env adv tr agree bt small blk fmt with ⟨ok, -⟩ | ⟨buf, room⟩
    · exact absurd ok notOk
    · refine Or.inr ⟨buf, ?_⟩
      rcases tail with ⟨-, o, -⟩ | ⟨-, n, rest⟩
      · rw [o]; exact room
      · have := (format_prefix.2.2.1 _ _ _ _ _ rest).1.length_le
        omega
  | last g1 g2 blk nz =>
    obtain ⟨t, outN, rN, adv, tr, bt, small, lo, hi, fmt, tail⟩ :=
      header env framed tracks agree g1 g2 format
    rw [eq0_small lo hi] at nz
    rcases tail with ⟨-, o, r⟩ | ⟨z, -⟩
    · subst o r
      rcases blockOf_format env adv tr agree bt small blk fmt with ok | ⟨buf, -⟩
      · exact Or.inl ok
      · exact absurd buf okBuf
    · simp [z] at nz
  | more g1 g2 blk z _ ih =>
    obtain ⟨t, outN, rN, adv, tr, bt, small, lo, hi, fmt, tail⟩ :=
      header env framed tracks agree g1 g2 format
    rw [eq0_small lo hi] at z
    rcases tail with ⟨o, -⟩ | ⟨-, n, rest⟩
    · simp [o] at z
    rcases blockOf_format env adv tr agree bt small blk fmt with ⟨-, tr'⟩ | ⟨buf, -⟩
    · have env0 := env
      obtain ⟨_, cap0, _, _, _, ffd, destBelow, _, sizeFits, _, _, hdr⟩ := env
      have adv0 := adv
      obtain ⟨len, ⟨_, _, dsEq, deEq, _, sane⟩, _⟩ := adv
      rw [hdr] at dsEq deEq
      simp only at dsEq deEq
      have hs : Data.size = 618 := rfl
      obtain ⟨adv', -⟩ := blockOfM_advance (by omega) (by omega) sane
        ⟨by omega, by omega, by omega⟩ blk
      have bitsEq : rN = ⟨bits, rN.pos⟩ := by
        have := formatBlockOf_bits fmt
        cases rN; simp_all
      rw [bitsEq] at rest
      have back : (outN.map Int.ofNat).map Int.toNat = outN := by
        rw [List.map_map]; exact List.map_id'' (fun _ => rfl) _
      exact ih (advance_trans adv0 adv') tr' (fuel := n) (by rw [back]; exact rest)
    · exact absurd buf okBuf

end Meaning_BlocksRunFormat_
export Meaning_BlocksRunFormat_ (blocksRun_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FormatBits_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem byteBits_length (b : Nat) : (ZlibFormat.byteBits b).length = 8 := by
  simp [ZlibFormat.byteBits]

theorem bitsOfBytes_length (l : List Nat) :
    (ZlibFormat.bitsOfBytes l).length = 8 * l.length := by
  induction l with
  | nil => simp [ZlibFormat.bitsOfBytes]
  | cons a l ih =>
    simp only [ZlibFormat.bitsOfBytes, List.flatMap_cons, List.length_append] at ih ⊢
    rw [byteBits_length, ih]; simp; omega

theorem bitsOfBytes_getD (l : List Nat) (i : Nat) (hi : i < 8 * l.length) :
    (ZlibFormat.bitsOfBytes l).getD i 0 = l.getD (i / 8) 0 / 2 ^ (i % 8) % 2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have e : ZlibFormat.bitsOfBytes (a :: l) = ZlibFormat.byteBits a ++ ZlibFormat.bitsOfBytes l := by
      simp [ZlibFormat.bitsOfBytes]
    rw [e, List.getD_eq_getElem?_getD]
    by_cases h8 : i < 8
    · rw [List.getElem?_append_left (by rw [byteBits_length]; exact h8)]
      have : i / 8 = 0 := by omega
      have : i % 8 = i := by omega
      simp [ZlibFormat.byteBits, *]
    · rw [List.getElem?_append_right (by rw [byteBits_length]; omega), byteBits_length]
      simp at hi
      rw [← List.getD_eq_getElem?_getD, ih (i - 8) (by omega)]
      have : i / 8 = (i - 8) / 8 + 1 := by omega
      have : i % 8 = (i - 8) % 8 := by omega
      simp [*]

theorem formatBits_agree {src : List Int} {k : Nat} (bytes : ByteString src) (within : k ≤ src.length) :
    BitsAgree src (formatBits src k) ∧ (formatBits src k).length = 8 * k := by
  have len : (formatBits src k).length = 8 * k := by
    simp [formatBits, bitsOfBytes_length]; omega
  refine ⟨⟨by omega, fun i hi => ?_⟩, len⟩
  rw [len] at hi
  unfold formatBits vbit
  rw [bitsOfBytes_getD _ _ (by simp; omega), if_pos (by omega)]
  have : i / 8 < k := by omega
  simp [List.getD_eq_getElem?_getD, this]
  cases src[i / 8]? <;> simp

end Meaning_FormatBits_
export Meaning_FormatBits_ (formatBits_agree)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_UncompressRunFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm32_nonneg (value : Int) : 0 ≤ BV.norm 32 value := by
  bv_omega

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem norm32_lt (value : Int) : BV.norm 32 value < 4294967296 := by
  rw [norm_eqw]; exact Int.emod_lt_of_pos _ (by decide)

theorem norm32_self {value : Int} (low : 0 ≤ value) (high : value < 4294967296) :
    BV.norm 32 value = value := by
  rw [norm_eqw]; exact Int.emod_eq_of_lt low high

set_option maxRecDepth 10000 in
theorem image_length : (StaticMemory.image.length : Int) = StaticMemory.firstFree := by
  decide

theorem cell_setCell_self {contents : List Int} {address value : Int}
    (nonneg : 0 ≤ address) (inside : address < contents.length) :
    cell (setCell contents address value) address = value := by
  unfold cell setCell
  have hlt : address.toNat < contents.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
  rfl

theorem slice_setCell_apart {contents : List Int} {address base length value : Int}
    (nonneg : 0 ≤ address) (baseNonneg : 0 ≤ base)
    (apart : address < base ∨ base + length ≤ address) :
    slice (setCell contents address value) base length = slice contents base length := by
  unfold slice setCell
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_take, List.length_drop, List.length_set] at h1
    simp only [List.getElem_take, List.getElem_drop, List.getElem_set]
    split
    · omega
    · rfl

theorem uncompressRun_format {heapTop dest destLen source sourceLen result : Int}
    {contents final : List Int} {k : Nat} {plain : List Int}
    (regions : CallRegions contents heapTop dest destLen source sourceLen)
    (bytes : ByteString (slice contents source sourceLen))
    (run : UncompressRun heapTop [dest, destLen, source, sourceLen] contents result final)
    (within : k ≤ sourceLen.toNat)
    (decodes : ZlibFormat.decodeDeflate ((slice contents source sourceLen).take k) = some plain) :
    (result = TINF_OK ∧ cell final destLen = plain.length ∧ slice final dest plain.length = plain) ∨
      (result = TINF_BUF_ERROR ∧ BV.norm 32 (cell contents destLen) < plain.length) := by
  obtain ⟨static, stack, ffSrc, srcLenNonneg, srcEnd, ffDestLen, destLenTop, ffDest, destEnd,
    disj⟩ := regions
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_true, false_implies, implies_true] at disj
  have ffPos : (0 : Int) < StaticMemory.firstFree := by decide
  have himg := image_length
  have sizeStack : Data.size ≤ stackCells := by decide
  have sizeHdr : hdrCells ≤ Data.size := by decide
  have hdrPos : (0 : Int) ≤ hdrCells := by decide
  have capNonneg := norm32_nonneg (cell contents destLen)
  have capLt := norm32_lt (cell contents destLen)
  generalize capDef : BV.norm 32 (cell contents destLen) = cap at *
  generalize srcDef : slice contents source sourceLen = src at *
  have srcLen : (src.length : Int) = sourceLen := by
    rw [← srcDef]; unfold slice; simp only [List.length_take, List.length_drop]; omega
  have hDest : (initHdr contents dest destLen source sourceLen).dest = dest := rfl
  have hDestStart : (initHdr contents dest destLen source sourceLen).destStart = dest := rfl
  have hDestEnd : (initHdr contents dest destLen source sourceLen).destEnd = dest + cap := by
    rw [← capDef]; rfl
  have hInit : initHdr contents dest destLen source sourceLen =
      { source := source, sourceEnd := source + src.length, tag := 0, bitcount := 0,
        overflow := 0, destStart := dest, dest := dest, destEnd := dest + cap } := by
    rw [srcLen, ← capDef]; rfl
  obtain ⟨code, c1, blocks, notOk, ok⟩ := run
  generalize hDef : initHdr contents dest destLen source sourceLen = H at *
  have nonneg : 0 ≤ heapTop := by omega
  have hcellsLen : H.cells.length = 8 := rfl
  have fitsC : heapTop.toNat + H.cells.length ≤ contents.length := by
    rw [hcellsLen]; unfold hdrCells at sizeHdr; omega
  have len0 : (putHdr contents heapTop H).length = contents.length :=
    Support.writeBlock_length nonneg fitsC
  have hdr0 : hdrOf (putHdr contents heapTop H) heapTop = H :=
    Support.hdrOf_putHdr nonneg (by omega)
  have sane : HdrSane (hdrOf (putHdr contents heapTop H) heapTop) := by
    rw [hdr0, hInit]
    refine ⟨by simp, by simp, ?_, by simp, ?_⟩
    · show source ≤ source + src.length; omega
    · show dest ≤ dest + cap; omega
  have destIn : Valid (putHdr contents heapTop H) (hdrOf (putHdr contents heapTop H) heapTop).destStart
      ((hdrOf (putHdr contents heapTop H) heapTop).destEnd -
        (hdrOf (putHdr contents heapTop H) heapTop).destStart) := by
    rw [hdr0]
    unfold IntermediateSpecs.Valid
    rw [len0, hDestStart, hDestEnd]
    refine ⟨by omega, by omega, by omega⟩
  obtain ⟨⟨len1, ⟨_, _, ds1, de1, _, ⟨_, _, _, sd1, de1'⟩⟩, _⟩, _⟩ :=
    Facts.blocksRun_advance nonneg (by omega) sane destIn blocks
  rw [hdr0] at ds1 de1
  have c1Len : c1.length = contents.length := by rw [len1, len0]
  -- the environment of the call
  let e : InflateEnv :=
    { d := heapTop, srcBase := source, src := src, destBase := dest, cap := cap,
      start := putHdr contents heapTop H }
  have env : EnvOk e := by
    refine ⟨bytes, capNonneg, capLt, ffSrc, by show source + src.length ≤ heapTop; omega, ffDest,
      destEnd, ?_, ?_, ?_, ?_, ?_⟩
    · show source + src.length ≤ dest ∨ dest + cap ≤ source; omega
    · show heapTop + Data.size ≤ (putHdr contents heapTop H).length; omega
    · show slice (putHdr contents heapTop H) source src.length = src
      rw [putHdr, Support.slice_writeBlock_apart nonneg fitsC (by omega) (by
        unfold Disjoint; rw [hcellsLen]; omega)]
      rw [srcLen]; exact srcDef
    · show StaticTables (putHdr contents heapTop H)
      unfold StaticTables at static ⊢
      unfold putHdr writeBlock
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
        Nat.min_eq_left (by omega)]
      exact static
    · show hdrOf (putHdr contents heapTop H) heapTop = _
      rw [hdr0, hInit]
  have framed : Advance e.d e.start e.start :=
    ⟨rfl, ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩, fun _ _ _ _ => rfl⟩
  have tracks : Tracks e e.start 0 [] := by
    show ReaderAt source src (hdrOf (putHdr contents heapTop H) heapTop) 0 ∧ ByteString [] ∧
      (hdrOf (putHdr contents heapTop H) heapTop).dest = dest + ([] : List Int).length ∧
      slice (putHdr contents heapTop H) dest ([] : List Int).length = []
    rw [hdr0, hInit]
    refine ⟨⟨rfl, by simp, by simp, by simp, by simp, by simp, ?_⟩, by simp [ByteString], by simp,
      by simp [slice]⟩
    simp [vbitsVal]
  -- the decoding, as ZlibFormat's reader on the first k bytes
  have kLen : k ≤ src.length := by omega
  have hbytes : ZlibFormat.bytesOfInts (src.take k) = some ((src.take k).map Int.toNat) := by
    unfold ZlibFormat.bytesOfInts
    rw [if_pos]
    rw [List.all_eq_true]
    intro x hx
    have := bytes x (List.mem_of_mem_take hx)
    simp [ZlibFormat.byteOk, this.1, this.2]
  unfold ZlibFormat.decodeDeflate at decodes
  rw [hbytes] at decodes
  simp only [Option.bind_eq_bind, Option.bind_some] at decodes
  obtain ⟨p, hp, rfl⟩ : ∃ p, ZlibFormat.decodeDeflateBytes ((src.take k).map Int.toNat) = some p ∧
      plain = p.map Int.ofNat := by
    revert decodes
    cases ZlibFormat.decodeDeflateBytes ((src.take k).map Int.toNat) with
    | none => simp
    | some p => intro h; exact ⟨p, rfl, by simpa using h.symm⟩
  have bitsDef : formatBits src k = ZlibFormat.bitsOfBytes ((src.take k).map Int.toNat) := rfl
  have bsLen : ((src.take k).map Int.toNat).length = k := by simp; omega
  generalize bsDef : (src.take k).map Int.toNat = bs at hp bsLen bitsDef
  unfold ZlibFormat.decodeDeflateBytes at hp
  dsimp only at hp
  obtain ⟨rF, format, guardOk⟩ : ∃ rF, ZlibFormat.decodeBlocks ((formatBits src k).length + 1)
      ⟨formatBits src k, 0⟩ [] = some (p, rF) ∧ (rF.pos + 7) / 8 = k := by
    rw [bitsDef]
    cases hd : ZlibFormat.decodeBlocks ((ZlibFormat.bitsOfBytes bs).length + 1)
        ⟨ZlibFormat.bitsOfBytes bs, 0⟩ [] with
    | none => rw [hd] at hp; simp at hp
    | some r =>
      obtain ⟨q, rF⟩ := r
      rw [hd] at hp
      by_cases g : (rF.pos + 7) / 8 = bs.length
      · simp [g, guard] at hp
        exact ⟨rF, by rw [hp], by rw [g, bsLen]⟩
      · simp [g, guard] at hp
        change Option.bind none _ = some p at hp
        simp at hp
  obtain ⟨agree, _⟩ := formatBits_agree bytes kLen
  have res := blocksRun_format (e := e) (out := []) env framed tracks agree blocks format
  rcases res with ⟨hc, tr⟩ | ⟨hc, big⟩
  · -- the blocks succeeded
    have hok := ok hc
    obtain ⟨⟨_, bcLow, bcHigh, bcMod, _, ovf, _⟩, _, hdest, hslice⟩ := tr
    simp only [e] at bcLow bcHigh bcMod ovf hdest hslice
    have noOvf : (hdrOf c1 heapTop).overflow = 0 := by
      rw [ovf, if_neg]
      omega
    simp only [noOvf] at hok
    split at hok
    · obtain ⟨hr, hf⟩ := hok
      left
      simp only [List.length_map] at hdest hslice
      have hval : BV.norm 32 ((hdrOf c1 heapTop).dest - (hdrOf c1 heapTop).destStart) =
          (p.length : Int) := by
        rw [hdest, ds1, hDestStart]
        have hsub : dest + (p.length : Int) - dest = p.length := by omega
        rw [hsub]
        exact norm32_self (by omega) (by omega)
      refine ⟨hr, ?_, ?_⟩
      · rw [hf, hval, cell_setCell_self (by omega) (by omega)]
        simp
      · rw [hf, slice_setCell_apart (by omega) (by omega) (by simp; omega)]
        simpa using hslice
    · rename_i hne
      exact absurd (by decide) hne
  · right
    obtain ⟨hr, _⟩ := notOk (by rw [hc]; decide)
    refine ⟨by rw [hr, hc], ?_⟩
    simpa using big

end Meaning_UncompressRunFormat_
export Meaning_UncompressRunFormat_ (uncompressRun_format)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_UncompressRunFrame_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm32_nonneg (value : Int) : 0 ≤ BV.norm 32 value := by
  bv_omega

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem norm32_lt (value : Int) : BV.norm 32 value < 4294967296 := by
  rw [norm_eqw]; exact Int.emod_lt_of_pos _ (by decide)

theorem norm32_self {value : Int} (low : 0 ≤ value) (high : value < 4294967296) :
    BV.norm 32 value = value := by
  rw [norm_eqw]; exact Int.emod_eq_of_lt low high

theorem cell_neg {contents : List Int} {address : Int} (neg : address < 0) :
    cell contents address = cell contents 0 := by
  unfold cell
  rw [Int.toNat_of_nonpos (by omega)]
  rfl

theorem cell_setCell_ne {contents : List Int} {address other value : Int}
    (nonneg : 0 ≤ address) (otherNonneg : 0 ≤ other) (ne : address ≠ other) :
    cell (setCell contents other value) address = cell contents address := by
  unfold cell setCell
  have hne : other.toNat ≠ address.toNat := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem cell_setCell_self {contents : List Int} {address value : Int}
    (nonneg : 0 ≤ address) (inside : address < contents.length) :
    cell (setCell contents address value) address = value := by
  unfold cell setCell
  have hlt : address.toNat < contents.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
  rfl

theorem uncompressRun_frame {heapTop dest destLen source sourceLen result : Int}
    {contents final : List Int}
    (regions : CallRegions contents heapTop dest destLen source sourceLen)
    (run : UncompressRun heapTop [dest, destLen, source, sourceLen] contents result final) :
    final.length = contents.length ∧
      (∀ address : Int, address < heapTop →
        ¬ (dest ≤ address ∧ address < dest + BV.norm 32 (cell contents destLen)) →
        address ≠ destLen → cell final address = cell contents address) ∧
      (result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) ∧
      (result = TINF_OK →
        0 ≤ cell final destLen ∧ cell final destLen ≤ BV.norm 32 (cell contents destLen)) := by
  obtain ⟨_, stack, ffSrc, srcLenNonneg, srcEnd, ffDestLen, destLenTop, ffDest, destEnd, _⟩ :=
    regions
  have ffPos : (0 : Int) < StaticMemory.firstFree := by
    unfold StaticMemory.firstFree StaticMemory.distBaseAddr StaticMemory.distBitsAddr
      StaticMemory.lengthBaseAddr StaticMemory.lengthBitsAddr StaticMemory.clcidxAddr
    omega
  have sizeStack : Data.size ≤ stackCells := by decide
  have sizeHdr : hdrCells ≤ Data.size := by decide
  have capNonneg := norm32_nonneg (cell contents destLen)
  have capLt := norm32_lt (cell contents destLen)
  generalize capDef : BV.norm 32 (cell contents destLen) = cap at *
  have hDest : (initHdr contents dest destLen source sourceLen).dest = dest := rfl
  have hDestStart : (initHdr contents dest destLen source sourceLen).destStart = dest := rfl
  have hDestEnd : (initHdr contents dest destLen source sourceLen).destEnd = dest + cap := by
    rw [← capDef]; rfl
  obtain ⟨code, c1, blocks, notOk, ok⟩ := run
  generalize hDef : initHdr contents dest destLen source sourceLen = H at *
  have nonneg : 0 ≤ heapTop := by omega
  have hcellsLen : H.cells.length = 8 := rfl
  have bc : H.bitcount = 0 := by rw [← hDef]; rfl
  have fitsC : heapTop.toNat + H.cells.length ≤ contents.length := by
    rw [hcellsLen]; unfold hdrCells at sizeHdr; omega
  have len0 : (putHdr contents heapTop H).length = contents.length :=
    Support.writeBlock_length nonneg fitsC
  have hdr0 : hdrOf (putHdr contents heapTop H) heapTop = H :=
    Support.hdrOf_putHdr nonneg (by omega)
  have below0 : ∀ address : Int, 0 ≤ address → address < heapTop →
      cell (putHdr contents heapTop H) address = cell contents address := fun address an ab =>
    Support.cell_writeBlock_outside nonneg fitsC an (Or.inl ab)
  have sane : HdrSane (hdrOf (putHdr contents heapTop H) heapTop) := by
    rw [hdr0]
    refine ⟨by omega, by omega, ?_, by omega, ?_⟩
    · rw [← hDef]; show source ≤ source + sourceLen; omega
    · rw [hDest, hDestEnd]; omega
  have destIn : Valid (putHdr contents heapTop H) (hdrOf (putHdr contents heapTop H) heapTop).destStart
      ((hdrOf (putHdr contents heapTop H) heapTop).destEnd -
        (hdrOf (putHdr contents heapTop H) heapTop).destStart) := by
    rw [hdr0]
    unfold IntermediateSpecs.Valid
    rw [len0, hDestStart, hDestEnd]
    refine ⟨by omega, by omega, by omega⟩
  obtain ⟨⟨len1, ⟨_, _, ds1, de1, _, ⟨_, _, _, sd1, de1'⟩⟩, frame1⟩, codes⟩ :=
    Facts.blocksRun_advance nonneg (by omega) sane destIn blocks
  rw [hdr0] at ds1 de1 frame1
  -- c1 keeps every nonnegative cell below heapTop outside the destination
  have keep1 : ∀ address : Int, 0 ≤ address → address < heapTop →
      ¬ (dest ≤ address ∧ address < dest + cap) → cell c1 address = cell contents address := by
    intro address an ab out
    rw [frame1 address an ab (by
      rw [hDest]; intro ⟨l, r⟩; exact out ⟨l, by omega⟩), below0 address an ab]
  have c1Len : c1.length = contents.length := by rw [len1, len0]
  -- final is c1 or c1 with destLen set
  have shape : (final = c1 ∧ result ≠ TINF_OK) ∨
      (final = setCell c1 destLen (BV.norm 32 ((hdrOf c1 heapTop).dest -
        (hdrOf c1 heapTop).destStart)) ∧ result = TINF_OK) ∨
      (final = c1 ∧ result = TINF_DATA_ERROR) := by
    by_cases hc : code = TINF_OK
    · have := ok hc
      simp only at this
      split at this
      · exact Or.inr (Or.inl ⟨this.2, this.1⟩)
      · exact Or.inr (Or.inr ⟨this.2, this.1⟩)
    · obtain ⟨r, f⟩ := notOk hc
      exact Or.inl ⟨f, by rw [r]; exact hc⟩
  have frameNonneg : ∀ address : Int, 0 ≤ address → address < heapTop →
      ¬ (dest ≤ address ∧ address < dest + cap) → address ≠ destLen →
      cell final address = cell contents address := by
    intro address an ab out ne
    rcases shape with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact keep1 address an ab out
    · rw [cell_setCell_ne an (by omega) ne]; exact keep1 address an ab out
    · exact keep1 address an ab out
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases shape with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact c1Len
    · unfold setCell; rw [List.length_set]; exact c1Len
    · exact c1Len
  · intro address ab out ne
    by_cases an : 0 ≤ address
    · exact frameNonneg address an ab out ne
    · rw [cell_neg (by omega), cell_neg (contents := contents) (by omega)]
      exact frameNonneg 0 (Int.le_refl _) (by omega) (by omega) (by omega)
  · by_cases hc : code = TINF_OK
    · have := ok hc
      simp only at this
      split at this
      · exact Or.inl this.1
      · exact Or.inr (Or.inl this.1)
    · obtain ⟨r, _⟩ := notOk hc
      rw [r]; exact codes
  · intro hr
    rcases shape with ⟨_, hne⟩ | ⟨rfl, _⟩ | ⟨_, hd⟩
    · exact absurd hr hne
    · rw [cell_setCell_self (by omega) (by omega)]
      rw [ds1, hDestStart]
      have v0 : 0 ≤ (hdrOf c1 heapTop).dest - dest := by omega
      have v1 : (hdrOf c1 heapTop).dest - dest ≤ cap := by omega
      rw [norm32_self v0 (by omega)]
      exact ⟨v0, v1⟩
    · rw [hr] at hd; exact absurd hd (by decide)

end Meaning_UncompressRunFrame_
export Meaning_UncompressRunFrame_ (uncompressRun_frame)
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ZlibRunCorrect_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

def NatBytes (values : List Nat) : Prop := ∀ value ∈ values, value < 256

theorem readBit_le {r r' : ZlibFormat.Reader} {b : Nat}
    (h : r.readBit = some (b, r')) : b ≤ 1 := by
  unfold ZlibFormat.Reader.readBit at h
  cases hb : r.bits[r.pos]? with
  | none => simp [hb] at h
  | some bit =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    by_cases g : bit ≤ 1
    · simp [g, guard] at h
      omega
    · simp only [g, guard, if_false] at h; cases h

theorem readBits_lt : ∀ (n : Nat) {r r' : ZlibFormat.Reader} {v : Nat},
    r.readBits n = some (v, r') → v < 2 ^ n
  | 0, r, r', v, h => by
    simp [ZlibFormat.Reader.readBits] at h
    omega
  | n + 1, r, r', v, h => by
    simp only [ZlibFormat.Reader.readBits, Option.bind_eq_bind] at h
    cases h1 : r.readBit with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨low, next⟩ := p
      simp only [h1, Option.bind_some] at h
      cases h2 : next.readBits n with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨high, fin⟩ := q
        simp only [h2, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        have := readBit_le h1
        have := readBits_lt n h2
        rw [Nat.pow_succ]
        omega

theorem readBytes_bytes : ∀ (n : Nat) {r r' : ZlibFormat.Reader} {bs : List Nat},
    r.readBytes n = some (bs, r') → NatBytes bs
  | 0, r, r', bs, h => by
    simp [ZlibFormat.Reader.readBytes] at h
    rw [h.1]; intro v hv; simp at hv
  | n + 1, r, r', bs, h => by
    simp only [ZlibFormat.Reader.readBytes, Option.bind_eq_bind] at h
    cases h1 : r.readBits 8 with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨byte, next⟩ := p
      simp only [h1, Option.bind_some] at h
      cases h2 : next.readBytes n with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨rest, fin⟩ := q
        simp only [h2, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact readBits_lt 8 h1
        · exact readBytes_bytes n h2 v hv

theorem copyDistance_bytes : ∀ (count distance : Nat) {out res : List Nat},
    NatBytes out → ZlibFormat.copyDistance count distance out = some res → NatBytes res
  | 0, distance, out, res, hb, h => by
    simp [ZlibFormat.copyDistance] at h
    rw [← h]; exact hb
  | count + 1, distance, out, res, hb, h => by
    simp only [ZlibFormat.copyDistance, Option.bind_eq_bind] at h
    by_cases g : 0 < distance ∧ distance ≤ out.length
    · simp only [g, guard, Option.pure_def] at h
      refine copyDistance_bytes count distance ?_ h
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hb v hv
      · simp at hv
        rw [hv]
        cases he : out[out.length - distance]? with
        | none => simp
        | some x => exact hb x (List.mem_of_getElem? he)
    · simp only [g, guard, if_false] at h; cases h

theorem decodeCompressed_bytes (literal distance : List Nat) : ∀ (fuel : Nat)
    {r r' : ZlibFormat.Reader} {out res : List Nat},
    NatBytes out → ZlibFormat.decodeCompressed literal distance fuel r out = some (res, r') →
      NatBytes res
  | 0, r, r', out, res, hb, h => by simp [ZlibFormat.decodeCompressed] at h
  | fuel + 1, r, r', out, res, hb, h => by
    simp only [ZlibFormat.decodeCompressed, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨symbol, next⟩, _, h⟩ := h
    dsimp only at h
    split at h
    · refine decodeCompressed_bytes literal distance fuel ?_ h
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hb v hv
      · simp at hv; omega
    · split at h
      · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hb
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨_, _, _, _, _, _, _, _, _, _, copied, hc, h⟩ := h
        exact decodeCompressed_bytes literal distance fuel (copyDistance_bytes _ _ hb hc) h

theorem decodeStored_bytes {r r' : ZlibFormat.Reader} {out res : List Nat}
    (hb : NatBytes out) (h : ZlibFormat.decodeStored r out = some (res, r')) : NatBytes res := by
  simp only [ZlibFormat.decodeStored, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, ⟨bs, fin⟩, hbs, h⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hb v hv
  · exact readBytes_bytes _ hbs v hv

theorem decodeBlocks_bytes : ∀ (fuel : Nat) {r r' : ZlibFormat.Reader} {out res : List Nat},
    NatBytes out → ZlibFormat.decodeBlocks fuel r out = some (res, r') → NatBytes res
  | 0, r, r', out, res, hb, h => by simp [ZlibFormat.decodeBlocks] at h
  | fuel + 1, r, r', out, res, hb, h => by
    simp only [ZlibFormat.decodeBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨finalFlag, r1⟩, _, ⟨blockType, r2⟩, _, h⟩ := h
    have finish : ∀ (nextOut : List Nat) (nextR : ZlibFormat.Reader), NatBytes nextOut →
        (if finalFlag = 1 then pure (nextOut, nextR)
          else if finalFlag = 0 then ZlibFormat.decodeBlocks fuel nextR nextOut else none) =
          some (res, r') → NatBytes res := by
      intro nextOut nextR hn h
      split at h
      · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hn
      · split at h
        · exact decodeBlocks_bytes fuel hn h
        · cases h
    dsimp only at h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨o, q⟩, hs, h⟩ := h
      exact finish o q (decodeStored_bytes hb hs) h
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨o, q⟩, hs, h⟩ := h
        exact finish o q (decodeCompressed_bytes _ _ _ hb hs) h
      · split at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨_, _, ⟨o, q⟩, hs, h⟩ := h
          exact finish o q (decodeCompressed_bytes _ _ _ hb hs) h
        · simp at h

theorem bytesOfInts_of {values : List Int} (bytes : ByteString values) :
    ZlibFormat.bytesOfInts values = some (values.map Int.toNat) := by
  unfold ZlibFormat.bytesOfInts
  rw [if_pos]
  rw [List.all_eq_true]
  intro x hx
  have := bytes x hx
  simp [ZlibFormat.byteOk, this.1, this.2]

theorem guard_some {c : Prop} [Decidable c] {a : Unit} :
    (guard c : Option Unit) = some a ↔ c := by
  by_cases h : c <;> simp [h, guard] <;> rfl

theorem decodes_unpack {enc plain : List Int} (h : ZlibFormat.Decodes enc plain) :
    ByteString enc ∧ 6 ≤ enc.length ∧
      ((enc.map Int.toNat).getD 0 0) % 16 = 8 ∧ ((enc.map Int.toNat).getD 0 0) / 16 ≤ 7 ∧
      ((enc.map Int.toNat).getD 0 0 * 256 + (enc.map Int.toNat).getD 1 0) % 31 = 0 ∧
      (enc.map Int.toNat).getD 1 0 / 32 % 2 = 0 ∧
      ZlibFormat.decodeDeflate ((enc.drop 2).take (enc.length - 6)) = some plain ∧
      ByteString plain ∧
      ZlibFormat.adler32 (plain.map Int.toNat) =
        (enc.map Int.toNat).getD (enc.length - 4) 0 * 16777216 +
          (enc.map Int.toNat).getD (enc.length - 3) 0 * 65536 +
          (enc.map Int.toNat).getD (enc.length - 2) 0 * 256 +
          (enc.map Int.toNat).getD (enc.length - 1) 0 := by
  have bytes := ZlibFormat.encodedByteString h
  unfold ZlibFormat.Decodes ZlibFormat.decode at h
  rw [bytesOfInts_of bytes] at h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, h⟩ := h
  have hplain : plain = p.map Int.ofNat := by
    simp only [Option.pure_def, Option.some.injEq] at h; exact h.symm
  subst hplain
  have hlen : (enc.map Int.toNat).length = enc.length := List.length_map _
  have hpay : ((enc.map Int.toNat).drop 2).take ((enc.map Int.toNat).length - 6) =
      ((enc.drop 2).take (enc.length - 6)).map Int.toNat := by
    rw [hlen, List.map_take, List.map_drop]
  have htr : (enc.map Int.toNat).drop (2 + ((enc.map Int.toNat).length - 6)) =
      (enc.map Int.toNat).drop (2 + (enc.length - 6)) := by rw [hlen]
  generalize bsDef : enc.map Int.toNat = bs at hp hlen hpay htr ⊢
  unfold ZlibFormat.decodeBytes at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def,
    Option.some.injEq] at hp
  obtain ⟨_, h6, _, g1, _, g2, _, g3, _, g4, q, hq, _, hadler, rfl⟩ := hp
  have h6' : 6 ≤ enc.length := by omega
  have hdrop : ∀ i : Nat, (bs.drop (2 + (bs.length - 6))).getD i 0 = bs.getD (enc.length - 4 + i) 0 := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega
  rw [hdrop, hdrop, hdrop, hdrop] at hadler
  have pb : NatBytes q := by
    unfold ZlibFormat.decodeDeflateBytes at hq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def,
      Option.some.injEq] at hq
    obtain ⟨⟨o, fin⟩, hd, _, _, rfl⟩ := hq
    exact decodeBlocks_bytes _ (fun v hv => by simp at hv) hd
  refine ⟨bytes, h6', g1, g2, g3, g4, ?_, ?_, ?_⟩
  · unfold ZlibFormat.decodeDeflate
    have sub : ByteString ((enc.drop 2).take (enc.length - 6)) := fun v hv =>
      bytes v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    rw [bytesOfInts_of sub, ← hpay]
    simp [hq]
  · intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have := pb w hw
    constructor <;> simp <;> omega
  · rw [List.map_map]
    have : (Int.toNat ∘ Int.ofNat) = id := by funext x; simp
    rw [this, List.map_id, hadler]
    have e1 : enc.length - 4 + 1 = enc.length - 3 := by omega
    have e2 : enc.length - 4 + 2 = enc.length - 2 := by omega
    have e3 : enc.length - 4 + 3 = enc.length - 1 := by omega
    rw [e1, e2, e3, Nat.add_zero]

theorem bt_mul_nat (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : x * y < 2 ^ 32) :
    BV.binaryTotal 32 .mul (x : Int) (y : Int) = ((x * y : Nat) : Int) := by
  bv_omega

theorem bt_add_nat (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : x + y < 2 ^ 32) :
    BV.binaryTotal 32 .add (x : Int) (y : Int) = ((x + y : Nat) : Int) := by
  bv_omega

theorem bt_urem31_nat (x : Nat) (hx : x < 2 ^ 32) :
    BV.binaryTotal 32 .urem (x : Int) 31 = ((x % 31 : Nat) : Int) := by
  bv_omega

theorem bt_and_nat (x m : Nat) (hx : x < 2 ^ 32) (hm : m < 2 ^ 32) :
    BV.binaryTotal 32 .and (x : Int) (m : Int) = ((x &&& m : Nat) : Int) := by
  rw [bv_and, Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem bt_lshr4_nat (x : Nat) (hx : x < 2 ^ 32) :
    BV.binaryTotal 32 .lshr (x : Int) 4 = ((x / 16 : Nat) : Int) := by
  bv_omega

theorem rel_eq_nat (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    BV.relation 32 .eq (x : Int) (y : Int) = decide (x = y) := by
  bv_omega

theorem rel_slt_nat (x y : Nat) (hx : x < 2147483648) (hy : y < 2147483648) :
    BV.relation 32 .slt (x : Int) (y : Int) = decide (x < y) := by
  bv_omega

theorem headerOk_of {c f : Nat} (hc : c < 256) (hf : f < 256) (g1 : c % 16 = 8)
    (g2 : c / 16 ≤ 7) (g3 : (c * 256 + f) % 31 = 0) (g4 : f / 32 % 2 = 0) :
    zlibHeaderOk (c : Int) (f : Int) = true := by
  unfold zlibHeaderOk
  have a15 : c &&& 15 = c % 16 := Nat.and_two_pow_sub_one_eq_mod c 4
  have a32 : f &&& 32 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_two_pow]
    by_cases hi : 5 = i
    · subst hi
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp [g4]
    · simp [hi]
  have e256 : ((256 : Nat) : Int) = 256 := rfl
  have e15 : ((15 : Nat) : Int) = 0x0F := rfl
  have e32 : ((32 : Nat) : Int) = 0x20 := rfl
  have e0 : ((0 : Nat) : Int) = 0 := rfl
  have e8 : ((8 : Nat) : Int) = 8 := rfl
  have e7 : ((7 : Nat) : Int) = 7 := rfl
  rw [← e256, bt_mul_nat 256 c (by omega) (by omega) (by omega),
    bt_add_nat _ f (by omega) (by omega) (by omega), bt_urem31_nat _ (by omega), ← e0,
    rel_eq_nat _ _ (by omega) (by omega), ← e15, bt_and_nat c 15 (by omega) (by omega), a15, ← e8,
    rel_eq_nat _ _ (by omega) (by omega), bt_lshr4_nat c (by omega), ← e7,
    rel_slt_nat _ _ (by omega) (by omega), ← e32, bt_and_nat f 32 (by omega) (by omega), a32,
    rel_eq_nat _ _ (by omega) (by omega)]
  have : (c * 256 + f) = 256 * c + f := by omega
  rw [← this]
  simp [g1, g3]
  omega

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem bt_sub32 (a b : Int) : BV.binaryTotal 32 .sub a b = (a - b) % 4294967296 := by
  bv_omega

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := by
  bv_omega

theorem rel_ult32 (a b : Int) :
    BV.relation 32 .ult a b = decide (a % 4294967296 < b % 4294967296) :=
  relation_ult 32 a b

theorem norm8_byte {b : Int} (h0 : 0 ≤ b) (h1 : b < 256) : BV.norm 8 b = ((b.toNat : Nat) : Int) := by
  rw [norm_eqw, Int.emod_eq_of_lt h0 (by omega)]
  omega

theorem norm32_self {value : Int} (low : 0 ≤ value) (high : value < 4294967296) :
    BV.norm 32 value = value := by
  rw [norm_eqw]; exact Int.emod_eq_of_lt low high

theorem slice_getD {contents : List Int} {base len : Int} {j : Nat} (hb : 0 ≤ base)
    (hj : (j : Int) < len) : (slice contents base len).getD j 0 = cell contents (base + j) := by
  unfold slice cell
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop]
  congr 2
  omega

theorem getD_map_toNat (l : List Int) (i : Nat) :
    (l.map Int.toNat).getD i 0 = (l.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem zlibRun_correct {heapTop dest destLen source sourceLen result : Int}
    {contents final : List Int}
    (fits : FitsUInt sourceLen) (regions : CallRegions contents heapTop dest destLen source sourceLen)
    (bytes : ByteString (slice contents source sourceLen))
    (run : ZlibRun heapTop [dest, destLen, source, sourceLen] contents result final) :
    let input := slice contents source sourceLen
    let cap := BV.norm 32 (cell contents destLen)
    final.length = contents.length ∧
      (∀ address : Int, address < heapTop → ¬ (dest ≤ address ∧ address < dest + cap) →
        address ≠ destLen → cell final address = cell contents address) ∧
      (result = TINF_OK ∨ result = TINF_DATA_ERROR) ∧
      (result = TINF_OK → 0 ≤ cell final destLen ∧ cell final destLen ≤ cap ∧
        ∀ (k : Nat) (plain : List Int), k + 6 ≤ input.length →
          ZlibFormat.Decodes (zlibConsumed input k) plain →
            slice final dest (cell final destLen) = plain) ∧
      (∀ plain : List Int, ZlibFormat.Decodes input plain → plain.length ≤ cap →
        result = TINF_OK ∧ cell final destLen = plain.length ∧ slice final dest plain.length = plain) := by
  intro input cap
  have regions0 := regions
  obtain ⟨static, stack, ffSrc, srcLenNonneg, srcEnd, ffDestLen, destLenTop, ffDest, destEnd,
    disj⟩ := regions
  have ffPos : (0 : Int) < StaticMemory.firstFree := by decide
  have stackPos : (0 : Int) ≤ stackCells := by decide
  have inputLen : (input.length : Int) = sourceLen := by
    show ((slice contents source sourceLen).length : Int) = sourceLen
    unfold slice; simp only [List.length_take, List.length_drop]; omega
  have capDef : cap = BV.norm 32 (cell contents destLen) := rfl
  have capLt : cap < 4294967296 := by rw [capDef, norm_eqw]; exact Int.emod_lt_of_pos _ (by decide)
  have bytesAt : ∀ j : Nat, (j : Int) < sourceLen →
      cell contents (source + j) = input.getD j 0 ∧ 0 ≤ input.getD j 0 ∧ input.getD j 0 < 256 := by
    intro j hj
    have e := slice_getD (contents := contents) (base := source) (len := sourceLen) (j := j)
      (by omega) hj
    have mem : input.getD j 0 ∈ input := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    exact ⟨e.symm, bytes _ mem⟩
  have fromDecodes : ∀ plain, ZlibFormat.Decodes input plain → 6 ≤ sourceLen ∧
      zlibHeaderOk (BV.norm 8 (cell contents source)) (BV.norm 8 (cell contents (source + 1))) =
        true := by
    intro plain dec
    obtain ⟨_, h6, g1, g2, g3, g4, -⟩ := decodes_unpack dec
    have n6 : 6 ≤ sourceLen := by omega
    obtain ⟨c0, c0l, c0h⟩ := bytesAt 0 (by omega)
    obtain ⟨c1, c1l, c1h⟩ := bytesAt 1 (by omega)
    have c0' : cell contents source = input.getD 0 0 := by simpa using c0
    have c1' : cell contents (source + 1) = input.getD 1 0 := by simpa using c1
    refine ⟨n6, ?_⟩
    rw [c0', c1', norm8_byte c0l c0h, norm8_byte c1l c1h]
    simp only [getD_map_toNat] at g1 g2 g3 g4
    exact headerOk_of (by omega) (by omega) g1 g2 g3 g4
  unfold ZlibRun at run
  dsimp only at run
  by_cases hshort : BV.relation 32 .ult sourceLen 6 = true
  · rw [if_pos hshort] at run
    obtain ⟨hr, rfl⟩ := run
    have short : sourceLen < 6 := by
      rw [rel_ult32] at hshort
      have := of_decide_eq_true hshort
      obtain ⟨f0, f1⟩ := fits
      rw [Int.emod_eq_of_lt f0 f1] at this
      omega
    refine ⟨rfl, fun _ _ _ _ => rfl, Or.inr hr, fun h => absurd (h.symm.trans hr) (by decide), ?_⟩
    intro plain dec _
    exact absurd (fromDecodes plain dec).1 (by omega)
  rw [if_neg hshort] at run
  have n6 : 6 ≤ sourceLen := by
    rw [rel_ult32] at hshort
    have := of_decide_eq_false (Bool.eq_false_iff.mpr hshort)
    obtain ⟨f0, f1⟩ := fits
    rw [Int.emod_eq_of_lt f0 f1] at this
    omega
  by_cases hhdr : (!zlibHeaderOk (BV.norm 8 (cell contents source))
      (BV.norm 8 (cell contents (source + 1)))) = true
  · rw [if_pos hhdr] at run
    obtain ⟨hr, rfl⟩ := run
    refine ⟨rfl, fun _ _ _ _ => rfl, Or.inr hr, fun h => absurd (h.symm.trans hr) (by decide), ?_⟩
    intro plain dec _
    rw [(fromDecodes plain dec).2] at hhdr
    simp at hhdr
  rw [if_neg hhdr] at run
  obtain ⟨res, c1, urun, rfl, notOk, ok⟩ := run
  obtain ⟨f0, f1⟩ := fits
  have sub6 : BV.binaryTotal 32 .sub sourceLen 6 = sourceLen - 6 := by
    rw [bt_sub32]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have sub4 : BV.binaryTotal 32 .sub sourceLen 4 = sourceLen - 4 := by
    rw [bt_sub32]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [sub6] at urun
  rw [sub4] at ok
  have regions' : CallRegions contents heapTop dest destLen (source + 2) (sourceLen - 6) := by
    refine ⟨static, stack, by omega, by omega, by omega, ffDestLen, destLenTop, ffDest, destEnd, ?_⟩
    simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, and_true, false_implies, implies_true] at disj ⊢
    omega
  have innerEq : slice contents (source + 2) (sourceLen - 6) = (input.drop 2).take (input.length - 6) := by
    show _ = ((slice contents source sourceLen).drop 2).take _
    have hlen : input.length - 6 = (sourceLen - 6).toNat := by omega
    rw [hlen]
    unfold slice
    rw [List.drop_take, List.drop_drop, List.take_take]
    have e1 : min (sourceLen - 6).toNat (sourceLen.toNat - 2) = (sourceLen - 6).toNat := by omega
    rw [e1, show (source + 2).toNat = source.toNat + 2 by omega]
  have bytes' : ByteString (slice contents (source + 2) (sourceLen - 6)) := by
    rw [innerEq]
    exact fun v hv => bytes v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  obtain ⟨fLen, fFrame, fCodes, fOk⟩ := uncompressRun_frame regions' urun
  have hresOk : result = TINF_OK → res = TINF_OK := by
    intro hr
    by_cases h : res = TINF_OK
    · exact h
    have := notOk h
    rw [hr] at this
    exact absurd this (by decide)
  refine ⟨fLen, fFrame, ?_, ?_, ?_⟩
  · by_cases h : res = TINF_OK
    · have := ok h
      split at this
      · exact Or.inl this
      · exact Or.inr this
    · exact Or.inr (notOk h)
  · intro hr
    have hres := hresOk hr
    obtain ⟨lo, hi⟩ := fOk hres
    refine ⟨lo, hi, ?_⟩
    intro k plain hk dec
    obtain ⟨_, _, _, _, _, _, hdd, -⟩ := decodes_unpack dec
    have encLen : (zlibConsumed input k).length = 2 + k + 4 := by
      unfold zlibConsumed
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have encPay : ((zlibConsumed input k).drop 2).take ((zlibConsumed input k).length - 6) =
        (slice contents (source + 2) (sourceLen - 6)).take k := by
      rw [encLen, innerEq, List.take_take, Nat.min_eq_left (by omega)]
      unfold zlibConsumed
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_take,
        List.take_append_of_le_length (by simp; omega)]
      simp only [show 2 + k + 4 - 6 = k by omega, show 2 + k - 2 = k by omega]
      rw [List.take_take, Nat.min_self]
    rw [encPay] at hdd
    rcases uncompressRun_format regions' bytes' urun (k := k) (by omega) hdd with
      ⟨_, hl, hs⟩ | ⟨hb, _⟩
    · rw [hl]; exact hs
    · rw [hres] at hb; exact absurd hb (by decide)
  · intro plain dec hcap
    obtain ⟨_, h6, _, _, _, _, hdd, pbytes, hadler⟩ := decodes_unpack dec
    have whole : (slice contents (source + 2) (sourceLen - 6)).take (input.length - 6) =
        (input.drop 2).take (input.length - 6) := by
      rw [innerEq, List.take_take, Nat.min_self]
    rw [← whole] at hdd
    rcases uncompressRun_format regions' bytes' urun (k := input.length - 6) (by omega) hdd with
      ⟨hres, hl, hs⟩ | ⟨_, big⟩
    · refine ⟨?_, hl, hs⟩
      have := ok hres
      rw [hl, norm32_self (by omega) (by omega), hs, adlerM_eq pbytes] at this
      have cellsByte : ∀ i : Int, 0 ≤ i → i < 4 →
          0 ≤ cell contents (source + (sourceLen - 4) + i) ∧
            cell contents (source + (sourceLen - 4) + i) < 256 := by
        intro i h0 h4
        obtain ⟨e, lo, hi⟩ := bytesAt (sourceLen - 4 + i).toNat (by omega)
        rw [show source + (sourceLen - 4) + i = source + (((sourceLen - 4 + i).toNat : Nat) : Int) by
          omega, e]
        exact ⟨lo, hi⟩
      have trailer : ∀ (i : Int) (j : Nat), 0 ≤ i → i < 4 → (j : Int) = sourceLen - 4 + i →
          cell contents (source + (sourceLen - 4) + i) = (((input.map Int.toNat).getD j 0 : Nat) : Int) := by
        intro i j h0 h4 hj
        rw [getD_map_toNat]
        obtain ⟨e, lo, _⟩ := bytesAt j (by omega)
        rw [show source + (sourceLen - 4) + i = source + (j : Int) by omega, e]
        omega
      have t0 := trailer 0 (input.length - 4) (by omega) (by omega) (by omega)
      have t1 := trailer 1 (input.length - 3) (by omega) (by omega) (by omega)
      have t2 := trailer 2 (input.length - 2) (by omega) (by omega) (by omega)
      have t3 := trailer 3 (input.length - 1) (by omega) (by omega) (by omega)
      rw [Int.add_zero] at t0
      have key : readBe32M contents (source + (sourceLen - 4)) =
          (ZlibFormat.adler32 (plain.map Int.toNat) : Int) := by
        rw [readBe32M_eq cellsByte, t0, t1, t2, t3, hadler]
        omega
      have relSelf : ∀ x : Int, BV.relation 32 .eq x x = true := fun x => by simp [bv_eq]
      rw [key, relSelf, if_pos rfl] at this
      exact this
    · rw [← capDef] at big; omega

end Meaning_ZlibRunCorrect_
export Meaning_ZlibRunCorrect_ (zlibRun_correct)
end TinfP.Meaning
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem setVar_vars (γ : Globals) (x : GVar) (v : Int) : (γ.setVar x v).vars = upd γ.vars x v := rfl
theorem cell_setCell_same {l : List Int} {p v : Int} (hp : 0 ≤ p) (hl : p < l.length) :
    cell (setCell l p v) p = v := by
  unfold cell setCell
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [show p.toNat < l.length by omega]

theorem cell_setCell_other {l : List Int} {p v a : Int} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (ne : a ≠ p) : cell (setCell l p v) a = cell l a := by
  unfold cell setCell
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set,
    if_neg (by omega)]

theorem slice_congr' {a b : List Int} {base len : Int} (hb : 0 ≤ base)
    (len_eq : a.length = b.length)
    (h : ∀ j : Nat, (j : Int) < len → cell a (base + j) = cell b (base + j)) :
    slice a base len = slice b base len := by
  unfold slice
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  · rw [List.getElem?_drop, List.getElem?_drop]
    have := h i (by omega)
    unfold cell at this
    rw [show (base + (i : Int)).toNat = base.toNat + i by omega] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
    by_cases hk : base.toNat + i < a.length
    · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at this ⊢
      simpa using this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rfl

set_option maxRecDepth 10000 in
theorem image_length' : StaticMemory.image.length = StaticMemory.firstFree.toNat := by
  decide

theorem main_wp : ProgramWp Γ TinfMain.spec TinfMain.program := by
  refine ⟨_, rfl, ?_⟩
  rintro σ₀ ⟨gv, ar, rfl, -⟩ pre
  simp only [TinfMain.spec, ProgramSpec.toSpec, zlibUncompress] at pre ⊢
  generalize hγ : ({ vars := gv, arrs := ar } : GlobalState) = γ at *
  obtain ⟨⟨memCap, ffArena, arenaCap, static⟩, bytes, srcFits, capFits, stack, srcR, destR, lenR,
    disj⟩ := pre
  simp only [RegionBefore, RegionValid] at srcR destR lenR
  have ffPos : (0 : Int) < StaticMemory.firstFree := by decide
  have stackPos : (0 : Int) ≤ stackCells := by decide
  show WpD F Γ zlibUncompressProgramMain _ _
  unfold zlibUncompressProgramMain
  tcall
  · simp only [ArenaReset.spec]; omega
  intro g1 hg1
  simp only [ArenaReset.spec] at hg1
  subst hg1
  generalize hM : memory γ = M at *
  rw [show Globals.setVar γ "heap_top" (γ.vars "tz_arena_base") =
    withMemory (Globals.setVar γ "heap_top" (γ.vars "tz_arena_base")) M by
      rw [← hM]; exact (withMemory_self _).symm]
  have capNorm : BV.norm 32 (γ.vars "tz_dest_cap") = γ.vars "tz_dest_cap" :=
    norm_of_range capFits.1 capFits.2
  tstep [withMemory_vars, setVar_vars, GVar.mk.injEq, capNorm]
  have heapEq : (Globals.setVar γ "heap_top" (γ.vars "tz_arena_base")).vars "heap_top" =
      γ.vars "tz_arena_base" := rfl
  have capEq' : (Globals.setVar γ "heap_top" (γ.vars "tz_arena_base")).vars "mem_cap" =
      γ.vars "mem_cap" := rfl
  generalize hg1 : Globals.setVar γ "heap_top" (γ.vars "tz_arena_base") = g1 at heapEq capEq' ⊢
  generalize hSrc : γ.vars "tz_source" = src at *
  generalize hSrcLen : γ.vars "tz_source_len" = srcLen at *
  generalize hDest : γ.vars "tz_dest" = dest at *
  generalize hCap : γ.vars "tz_dest_cap" = cap at *
  generalize hPtr : γ.vars "tz_dest_len_ptr" = ptr at *
  generalize hBase : γ.vars "tz_arena_base" = base at *
  have memCap' : γ.vars "mem_cap" = (M.length : Int) := memCap
  have mem2Len : (setCell M ptr cap).length = M.length := List.length_set ..
  have capCell : cell (setCell M ptr cap) ptr = cap := cell_setCell_same (by omega) (by omega)
  have same2 : ∀ a, 0 ≤ a → a ≠ ptr → cell (setCell M ptr cap) a = cell M a :=
    fun a ha ne => cell_setCell_other (by omega) ha ne
  have il := image_length'
  have capNorm' : BV.norm 32 cap = cap := norm_of_range capFits.1 capFits.2
  have srcNorm : BV.norm 32 srcLen = srcLen := norm_of_range srcFits.1 srcFits.2
  have regions : CallRegions (setCell M ptr cap) base dest ptr src srcLen := by
    unfold CallRegions
    simp only [capCell, capNorm', StaticTables, mem2Len]
    refine ⟨by unfold setCell; rw [List.take_set_of_le (by omega)]; exact static, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, disj⟩
  have regionEq : region γ src srcLen = slice M src srcLen := by
    simp [region, slice, hM]
  have disj' := disj
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_true] at disj'
  have srcSame : slice (setCell M ptr cap) src srcLen = slice M src srcLen :=
    slice_congr' (by omega) mem2Len (fun j hj => same2 _ (by omega) (by omega))
  have bytes2 : ByteString (slice (setCell M ptr cap) src srcLen) := by
    rw [srcSame, ← regionEq]; exact bytes
  refine WpD.seq_assoc ?_
  tcall [withMemory_vars, ← hg1, setVar_vars, GVar.mk.injEq, hDest, hPtr, hSrc, hSrcLen, srcNorm]
  · simp only [ZlibUncompress.spec, memory_withMemory, withMemory_vars, heapEq, capEq', memCap',
      mem2Len]
    exact ⟨trivial, srcFits, regions⟩
  intro value g2 hg2
  simp only [ZlibUncompress.spec, memory_withMemory, withMemory_vars, heapEq] at hg2
  obtain ⟨contents, run, rfl⟩ := hg2
  obtain ⟨fLen, frame, codes, okPart, complete⟩ := Meaning.zlibRun_correct srcFits regions bytes2 run
  rw [capCell, capNorm'] at frame okPart complete
  rw [srcSame] at okPart complete
  tstep
  rw [withMemory_withMemory, withMemory_setVar]
  apply gassign'
  · tev [withMemory_vars, setVar_vars, ← hg1, GVar.mk.injEq, hPtr, fLen, mem2Len]
  have regionDef : ∀ st b l, region st b l = slice (memory st) b l := fun _ _ _ => rfl
  have memF : ∀ (g : Globals) x v, memory (Globals.setVar g x v) = memory g := fun _ _ _ => rfl
  show zlibUncompressPost γ _
  unfold zlibUncompressPost
  simp only [Exit.state, regionDef, memF, memory_withMemory, setVar_vars, withMemory_vars, Lib.upd_apply,
    GVar.mk.injEq, String.reduceEq, if_true, if_false, hSrc, hSrcLen, hDest, hCap, hM]
  refine ⟨?_, codes, okPart, ?_⟩
  · refine slice_congr' (by omega) (by rw [fLen, mem2Len]) (fun j hj => ?_)
    rw [frame _ (by omega) (by omega) (by omega), same2 _ (by omega) (by omega)]
  · intro plain dec fits
    obtain ⟨hr, hl, hs⟩ := complete plain dec fits
    exact ⟨hr, hl, by rw [hl]; exact hs⟩

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section Hdr2
variable {M : List Int} {d : Int} {h : Hdr}
end Hdr2

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section TreeMem
variable {M : List Int} {t : Int} {T : Huff}

end TreeMem

end TinfP.Code
namespace TinfP.BuildTree
namespace BuildTree_FillPure_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

namespace FillPhaseProof

theorem norm_eq (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := bv_norm _ _

theorem relation_eq (width : Nat) (left right : Int) :
    BV.relation width .eq left right = decide (left % 2 ^ width = right % 2 ^ width) := bv_eq _ _ _

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := bv_ult _ _ _

theorem binaryTotal_add (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := bv_add _ _ _

theorem small_mod {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : v % 2 ^ w = v :=
  Int.emod_eq_of_lt h0 h1

theorem norm_small {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : BV.norm w v = v := by
  rw [norm_eq]; exact small_mod h0 h1

theorem lenAt_range (L : List Int) (j : Nat) : 0 ≤ lenAt L j ∧ lenAt L j < 256 := by
  unfold lenAt; rw [norm_eq]
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

def cnt (L : List Int) (k l : Nat) : Nat :=
  ((List.range k).filter (fun j => decide (lenAt L j = (l : Int)))).length

theorem cnt_zero (L : List Int) (l : Nat) : cnt L 0 l = 0 := by simp [cnt]

theorem cnt_succ (L : List Int) (k l : Nat) :
    cnt L (k + 1) l = cnt L k l + if lenAt L k = (l : Int) then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases e : lenAt L k = (l : Int) <;> simp [e]

def sumTo (c : List Int) (m : Nat) : Int := ((List.range m).map (fun j => c.getD j 0)).sum

theorem sumTo_zero (c : List Int) : sumTo c 0 = 0 := by simp [sumTo]

theorem sumTo_succ (c : List Int) (m : Nat) : sumTo c (m + 1) = sumTo c m + c.getD m 0 := by
  simp [sumTo, List.range_succ]

theorem sumTo_mono {c : List Int} (nonneg : ∀ j, 0 ≤ c.getD j 0) {m : Nat} :
    ∀ m', m ≤ m' → sumTo c m ≤ sumTo c m'
  | 0, h => by have : m = 0 := by omega
               subst this; exact Int.le_refl _
  | m' + 1, h => by
      rcases Nat.lt_or_eq_of_le h with h | h
      · have := sumTo_mono nonneg (m := m) m' (by omega)
        rw [sumTo_succ]; have := nonneg m'; omega
      · subst h; exact Int.le_refl _

theorem getD_set (c : List Int) (p j : Nat) (v : Int) :
    (c.set p v).getD j 0 = if j = p ∧ p < c.length then v else c.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : p = j
  · subst e
    by_cases hp : p < c.length
    · simp [hp]
    · simp [hp]
  · simp [e, Ne.symm e]

theorem sumTo_zeroes {c : List Int} (h : ∀ j, c.getD j 0 = 0) : ∀ m, sumTo c m = 0
  | 0 => sumTo_zero c
  | m + 1 => by rw [sumTo_succ, sumTo_zeroes h m, h]; rfl

theorem sumTo_set (c : List Int) (p : Nat) (v : Int) (hp : p < c.length) :
    ∀ m, sumTo (c.set p v) m = sumTo c m + if p < m then v - c.getD p 0 else 0
  | 0 => by simp [sumTo_zero]
  | m + 1 => by
      rw [sumTo_succ, sumTo_succ, sumTo_set c p v hp m, getD_set]
      by_cases e : m = p
      · subst e; simp [hp]; omega
      · by_cases h : p < m
        · simp [e, h, show p < m + 1 by omega]; omega
        · simp [e, h, show ¬ p < m + 1 by omega]

theorem countsM_inv (L : List Int) (n : Nat) (hn : n ≤ 288)
    (small : ∀ i, i < n → lenAt L i ≤ 15) :
    ∀ k, k ≤ n → ∀ counts maxSym,
      (List.range k).foldl (countStepM L) (some (List.replicate 16 0, BV.norm 32 (-1))) =
        some (counts, maxSym) →
      counts.length = 16 ∧ counts.getD 0 0 = 0 ∧ (∀ j, 0 ≤ counts.getD j 0) ∧
        sumTo counts 16 ≤ k ∧ ∀ l, 1 ≤ l → l ≤ 15 → counts.getD l 0 = cnt L k l := by
  intro k
  induction k with
  | zero =>
      intro _ counts maxSym h
      simp only [List.range_zero, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have g : ∀ j, (List.replicate 16 (0 : Int)).getD j 0 = 0 := by
        intro j; simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
      refine ⟨by simp, g 0, fun j => by rw [g]; decide, ?_, fun l _ _ => by rw [g, cnt_zero]; rfl⟩
      rw [sumTo_zeroes g]; decide
  | succ k ih =>
      intro hk counts maxSym h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases hacc : (List.range k).foldl (countStepM L)
          (some (List.replicate 16 0, BV.norm 32 (-1))) with
      | none => rw [hacc] at h; simp [countStepM] at h
      | some acc =>
        obtain ⟨c, m⟩ := acc
        obtain ⟨hlen, h0, hnn, hsum, hcnt⟩ := ih (by omega) c m hacc
        rw [hacc] at h
        have hl := lenAt_range L k
        have hl15 := small k (by omega)
        simp only [countStepM] at h
        split at h
        · split at h
          · rename_i _ heq
            rw [relation_eq] at heq
            simp only [decide_eq_true_eq] at heq
            have hz : lenAt L k = 0 := by
              rw [small_mod hl.1 (by omega)] at heq; simpa using heq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hlen, h0, hnn, by omega, fun l h1 h2 => ?_⟩
            rw [cnt_succ, hcnt l h1 h2, hz, if_neg (by omega)]
            simp
          · rename_i _ hne
            rw [relation_eq] at hne
            have hl1 : lenAt L k ≠ 0 := by intro e; rw [e] at hne; simp at hne
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hp : (lenAt L k).toNat < c.length := by omega
            have hc0 := hnn (lenAt L k).toNat
            have hle : c.getD (lenAt L k).toNat 0 ≤ sumTo c 16 := by
              have a1 := sumTo_mono hnn (m := (lenAt L k).toNat + 1) 16 (by omega)
              have a2 := sumTo_mono hnn (m := 0) (lenAt L k).toNat (by omega)
              rw [sumTo_succ] at a1; rw [sumTo_zero] at a2; omega
            have hval : BV.binaryTotal 16 .add (BV.norm 16 (c.getD (lenAt L k).toNat 0)) 1 =
                c.getD (lenAt L k).toNat 0 + 1 := by
              rw [binaryTotal_add, norm_small (w := 16) hc0 (by omega),
                small_mod (w := 16) (v := c.getD (lenAt L k).toNat 0 + 1) (by omega) (by omega)]
            rw [hval]
            refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
            · rw [getD_set]; simp only [show ¬ (0 = (lenAt L k).toNat) by omega, false_and,
                if_false]; exact h0
            · intro j; rw [getD_set]; split
              · omega
              · exact hnn j
            · rw [sumTo_set c _ _ hp]; simp only [show (lenAt L k).toNat < 16 by omega, if_true]
              omega
            · intro l h1 h2
              rw [getD_set, cnt_succ, Int.natCast_add, ← hcnt l h1 h2]
              by_cases e : l = (lenAt L k).toNat
              · rw [if_pos ⟨e, hp⟩, if_pos (by omega), e]; simp
              · rw [if_neg (fun h => e h.1), if_neg (by omega)]; simp
        · simp at h

def offStep (counts : List Int) (acc : Option (Int × Int × List Int)) (i : Nat) :
    Option (Int × Int × List Int) :=
  match acc with
  | none => none
  | some (available, numCodes, offs) =>
      let used := BV.norm 16 (counts.getD i 0)
      if BV.relation 32 .ult available used then none
      else
        some (BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub available used),
          BV.binaryTotal 32 .add numCodes used, offs.set i (BV.norm 16 numCodes))

theorem offsetsM_eq (counts : List Int) :
    offsetsM counts = (List.range 16).foldl (offStep counts) (some (1, 0, List.replicate 16 0)) :=
  rfl

theorem offsets_inv (c : List Int) (nonneg : ∀ j, 0 ≤ c.getD j 0) (tot : sumTo c 16 ≤ 288) :
    ∀ m, m ≤ 16 → ∀ a nc o,
      (List.range m).foldl (offStep c) (some (1, 0, List.replicate 16 0)) = some (a, nc, o) →
      nc = sumTo c m ∧ o.length = 16 ∧ ∀ l, l < m → o.getD l 0 = sumTo c l := by
  intro m
  induction m with
  | zero =>
      intro _ a nc o h
      simp only [List.range_zero, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp [sumTo_zero], by simp, fun l h => by omega⟩
  | succ m ih =>
      intro hm a nc o h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases hacc : (List.range m).foldl (offStep c) (some (1, 0, List.replicate 16 0)) with
      | none => rw [hacc] at h; simp [offStep] at h
      | some acc =>
        obtain ⟨a0, nc0, o0⟩ := acc
        obtain ⟨hnc, hlen, ho⟩ := ih (by omega) a0 nc0 o0 hacc
        rw [hacc] at h
        have s1 := sumTo_mono nonneg (m := m + 1) 16 hm
        have s0 := sumTo_mono nonneg (m := 0) m (by omega)
        rw [sumTo_succ] at s1; rw [sumTo_zero] at s0
        have hu0 := nonneg m
        have hu : BV.norm 16 (c.getD m 0) = c.getD m 0 := norm_small hu0 (by omega)
        simp only [offStep, hu] at h
        split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, rfl⟩ := h
          rw [binaryTotal_add, hnc, small_mod (by omega) (by omega),
            norm_small (by omega) (by omega)]
          refine ⟨by rw [sumTo_succ], by simp [hlen], fun l hl => ?_⟩
          rw [getD_set]
          by_cases e : l = m
          · subst e; simp [show l < o0.length by omega]
          · simp [e]; exact ho l (by omega)

end FillPhaseProof

end BuildTree_FillPure_
end TinfP.BuildTree
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof (cnt cnt_succ offStep offsetsM_eq)
section Model
variable {T0 : Huff} {L : List Int} {num : Int} {cs : List Int} {ms : Int}

end Model

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof (offsetsM_eq cnt_succ)
end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section DtModel
variable {C : List Int} {h0 h1 h2 h3 h4 : Hdr} {LT DT cl : Huff} {hlit hdist hclen res : Int}
  {Ls : List Int}

end DtModel

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section DtRef
variable {C : List Int} {d : Int} {h h' : Hdr} {LT DT LT' DT' : Huff}

variable (d0 : 0 ≤ d) (fit : d + 618 ≤ C.length) (sL : LT.WellSized) (sD : DT.WellSized)
include d0 fit sL sD

end DtRef

section DtInv
variable {C X : List Int} {d H : Int} {h h' : Hdr} {LT LT' : Huff}
variable (d0 : 0 ≤ d) (dH : d + 618 ≤ H) (HC : H ≤ C.length)
include d0 dH HC

end DtInv

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

/-- The globals of `tinf_decode_trees` once `lengths` is allocated. -/
abbrev g1 (γ : Globals) : Globals := γ.setVar "heap_top" (γ.vars "heap_top" + 320)

section DtCalls
variable {γ : Globals} {d : Int} {X : List Int} {h : Hdr} {LT : Huff} {l : Var → Int} {x : Var}
  {args : List Expr} {c : Cmd} {Q : Exit → Prop}
end DtCalls

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code
end TinfP.Code

theorem tinfMain_ok :
    LHL.WP.ProgramWp (specContracts LHL.Bench.ClibMain.TinfMain.program.table Tinf.Specs.contractTable) LHL.Bench.ClibMain.TinfMain.spec LHL.Bench.ClibMain.TinfMain.program := by
  exact TinfP.Code.main_wp
