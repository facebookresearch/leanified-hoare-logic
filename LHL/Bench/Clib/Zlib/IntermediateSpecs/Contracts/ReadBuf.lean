-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ReadBuf
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Base
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Adler32Z

/-!
# `read_buf`: contract

The contract of `ReadBuf`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, buf, size] => Ready state strm buf size
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, buf, size] =>
        let outcome := effect state strm buf size
        result = outcome.1 ∧ final = outcome.2
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- What `read_buf` reads and writes: the z_stream, the deflate state (for its
wrapper), the input, and `buf` with room for what is read; all disjoint. -/
structure ReadReady (state : Globals) (strm buf size : Int) : Prop where
  stream : RegionValid state strm ZStream.size
  block : RegionValid state (Functional.ZS.statePtr state strm) DeflateState.size
  input : RegionValid state (Functional.ZS.nextIn state strm) (Functional.ZS.availIn state strm)
  inputBytes : ByteString (Functional.ZS.input state strm)
  counts : Functional.UInt32 (Functional.ZS.availIn state strm) ∧ Functional.UInt32 size ∧
    0 ≤ Functional.ZS.totalIn state strm ∧
    Functional.ZS.totalIn state strm + Functional.ZS.availIn state strm < 18446744073709551616
  target : RegionValid state buf (min (Functional.ZS.availIn state strm) size) ∧ buf ≠ 0
  disjoint : PairwiseDisjoint
    [(strm, ZStream.size), (Functional.ZS.statePtr state strm, DeflateState.size),
     (Functional.ZS.nextIn state strm, Functional.ZS.availIn state strm),
     (buf, min (Functional.ZS.availIn state strm) size)]
  adler : Functional.field state (Functional.ZS.statePtr state strm) DeflateState.wrap = 1 →
    (Adler32Z.decodedSums (Functional.ZS.adler state strm)).1 < 65521 ∧
      (Adler32Z.decodedSums (Functional.ZS.adler state strm)).2 < 65521

/-- `read_buf(strm, buf, size)` reads the next `min(avail_in, size)` input bytes
into `buf` and returns their count: the input advances past them, `total_in`
counts them, and for a zlib stream the Adler-32 checksum covers them. When
nothing is read (`count = 0`) the checksum is left as it is: the packed sums
of no bytes are the checksum only when it fits in 32 bits. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, buf, size] => ReadReady state strm buf size
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, buf, size] =>
        let count := min (Functional.ZS.availIn state strm) size
        let read := (Functional.ZS.input state strm).take count.toNat
        result = count ∧
          region final buf count = read ∧
          Functional.ZS.nextIn final strm = Functional.ZS.nextIn state strm + count ∧
          Functional.ZS.availIn final strm = Functional.ZS.availIn state strm - count ∧
          Functional.ZS.totalIn final strm = Functional.ZS.totalIn state strm + count ∧
          (Functional.field state (Functional.ZS.statePtr state strm) DeflateState.wrap = 1 →
            count ≠ 0 →
            Functional.ZS.adler final strm =
              Adler32Z.packSums (ZlibFormat.adlerSums
                (Adler32Z.decodedSums (Functional.ZS.adler state strm)) (Functional.bytesNat read))) ∧
          (Functional.field state (Functional.ZS.statePtr state strm) DeflateState.wrap ≠ 1 ∨
              count = 0 →
            Functional.ZS.adler final strm = Functional.ZS.adler state strm) ∧
          Functional.MemOnly state final (fun index =>
            Functional.Span buf count index ∨ Functional.At (strm + ZStream.nextIn) index ∨
              Functional.At (strm + ZStream.availIn) index ∨
              Functional.At (strm + ZStream.totalIn) index ∨
              Functional.At (strm + ZStream.adler) index)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
end
