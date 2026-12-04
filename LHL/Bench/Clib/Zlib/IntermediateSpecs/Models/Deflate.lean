-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Adler32Z
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressFixedBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateEnd
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateFast
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateRle
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateSlow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateSlow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FillWindow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FlushPending
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Inflate
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutShortMsb
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ReadBuf

/-!
# `deflate`: definitions

The definitions filed under `Deflate` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/Deflate.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate.Adler32
open LHL LHL.Bench.Clib
def Ready := Adler32Z.Ready
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate.Adler32
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def Rejected (state : Globals) (strm flush : Int) : Prop :=
  DeflateStateCheck.result state strm ≠ 0 ∨ flush < 0 ∨
    Constants.Z_BLOCK < flush ∨
    PutByte.cell state (strm + ZStream.nextOut) = 0 ∨
    (PutByte.cell state (strm + ZStream.availIn) ≠ 0 ∧
      PutByte.cell state (strm + ZStream.nextIn) = 0) ∨
    let statePtr := PutByte.cell state (strm + ZStream.state)
    (PutByte.cell state (statePtr + DeflateState.status) = DeflateState.FINISH_STATE ∧
      flush ≠ Constants.Z_FINISH)

/-- On the first call, the zlib header is written through `pending_buf` before
the compression backend runs.  The reset cursor starts at the beginning of the
buffer and the bit accumulator is empty.  For non-stored strategies, the
symbol buffer is overlaid at
`pending_buf + lit_bufsize`; an empty symbol prefix and room for the largest
six-byte header keep those writes outside that future symbol area. -/
def InitialHeaderBudget (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.pending) = 0 ∧
    PutByte.cell state (statePtr + DeflateState.pendingOut) =
      PutByte.cell state (statePtr + DeflateState.pendingBuf) ∧
    BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr)) = 0 ∧
      (PutByte.cell state (statePtr + DeflateState.level) = 0 ∨
        (PutByte.cell state (statePtr + DeflateState.symNext) = 0 ∧
          PutByte.cell state (statePtr + DeflateState.pending) + 6 ≤
            PutByte.cell state (statePtr + DeflateState.litBufsize)))

/-- Minimal state for a call which can only drain an already-emitted footer.
No compression backend is reachable from this phase. -/
def FinishDrainReady (state : Globals) (statePtr flush : Int) : Prop :=
  DeflateSlow.ResumeStructural state statePtr ∧
    PutByte.cell state (statePtr + DeflateState.status) =
      DeflateState.FINISH_STATE ∧
    PutByte.cell state (statePtr + DeflateState.lookahead) = 0 ∧
    PutByte.cell state (statePtr + DeflateState.wrap) ≤ 0 ∧
    FillWindow.PendingBitsQuiescent state statePtr ∧
    flush = Constants.Z_FINISH

def ResumeProgress (before after : Globals) (statePtr : Int) : Prop :=
  DeflateSlow.ResumeStructural before statePtr → DeflateSlow.ResumeStructural after statePtr

def PublicProgress (before after : Globals) (statePtr strm : Int) : Prop :=
  FillWindow.MemoryFrame before after ∧
    PutByte.cell after (statePtr + DeflateState.strm) = strm ∧
    PutByte.cell after (strm + ZStream.state) = statePtr ∧
    PutByte.cell before (strm + ZStream.totalIn) ≤
      PutByte.cell after (strm + ZStream.totalIn) ∧
    PutByte.cell before (strm + ZStream.totalOut) ≤
      PutByte.cell after (strm + ZStream.totalOut) ∧
    DeflateStored.BufferProgress before after strm ∧
    ResumeProgress before after statePtr

abbrev BufferProgress := DeflateStored.BufferProgress

/-- Codec fact required at the terminal boundary of the public driver.  It is
stated solely from caller-visible stream fields, hence composes across an
arbitrary number of `deflate` calls and does not expose an implementation
trace. -/
def TerminalCodec (state : Globals) (strm : Int) : Prop :=
  let consumed := PutByte.cell state (strm + ZStream.totalIn)
  let produced := PutByte.cell state (strm + ZStream.totalOut)
  ZlibFormat.Decodes
    (region state (DeflateSlow.outputBase state strm) produced)
    (region state (DeflateSlow.inputBase state strm) consumed)

def FinishEffect (state : Globals) (statePtr strm : Int) : Globals :=
  let highChecksum := PutByte.cell state (strm + ZStream.adler)
  let afterHigh := PutShortMsb.effect state statePtr
    (BV.binaryTotal 32 .lshr highChecksum 16)
  let lowChecksum := PutByte.cell afterHigh (strm + ZStream.adler)
  let afterLow := PutShortMsb.effect afterHigh statePtr
    (BV.binaryTotal 32 .and lowChecksum 65535)
  let flushed := FlushPending.effect afterLow strm
  if 0 < PutByte.cell flushed (statePtr + DeflateState.wrap) then
    FillWindow.setField flushed statePtr DeflateState.wrap
      (-PutByte.cell flushed (statePtr + DeflateState.wrap))
  else flushed

def FinishReady (state : Globals) (statePtr strm flush : Int) : Prop :=
  if flush ≠ Constants.Z_FINISH then True
  else if PutByte.cell state (statePtr + DeflateState.wrap) ≤ 0 then
    PutByte.cell state (statePtr + DeflateState.pending) = 0 ∧
      TerminalCodec state strm ∧
      PutByte.cell state (strm + ZStream.availIn) = 0
  else
    let highChecksum := PutByte.cell state (strm + ZStream.adler)
    let afterHigh := PutShortMsb.effect state statePtr
      (BV.binaryTotal 32 .lshr highChecksum 16)
    let lowChecksum := PutByte.cell afterHigh (strm + ZStream.adler)
    let afterLow := PutShortMsb.effect afterHigh statePtr
      (BV.binaryTotal 32 .and lowChecksum 65535)
    PutShortMsb.Ready state statePtr
        (BV.binaryTotal 32 .lshr highChecksum 16) ∧
      PutShortMsb.Ready afterHigh statePtr
        (BV.binaryTotal 32 .and lowChecksum 65535) ∧
      FlushPending.Ready afterLow strm ∧
      let flushed := FlushPending.effect afterLow strm
      RegionValid flushed (statePtr + DeflateState.wrap) 1 ∧
        PublicProgress state (FinishEffect state statePtr strm) statePtr strm ∧
        (PutByte.cell (FinishEffect state statePtr strm)
            (statePtr + DeflateState.pending) = 0 →
          TerminalCodec (FinishEffect state statePtr strm) strm ∧
            PutByte.cell (FinishEffect state statePtr strm)
              (strm + ZStream.availIn) = 0)

def StrategyContinuationReady (state : Globals)
    (statePtr strm flush result : Int) : Prop :=
  let withStatus :=
    if result = DeflateState.finishStarted ∨
        result = DeflateState.finishDone then
      FillWindow.setField state statePtr DeflateState.status DeflateState.FINISH_STATE
    else state
  if result = DeflateState.needMore ∨
      result = DeflateState.finishStarted then
    if PutByte.cell withStatus (strm + ZStream.availOut) = 0 then
      RegionValid withStatus (statePtr + DeflateState.lastFlush) 1
    else True
  else if result = DeflateState.blockDone then
    FlushPending.Ready withStatus strm ∧
      let flushed := FlushPending.effect withStatus strm
      PublicProgress withStatus flushed statePtr strm ∧
        if PutByte.cell flushed (strm + ZStream.availOut) = 0 then
          RegionValid flushed (statePtr + DeflateState.lastFlush) 1
        else FinishReady flushed statePtr strm flush
  else FinishReady withStatus statePtr strm flush

def HeaderStart (state : Globals) (statePtr : Int) : Globals :=
  if PutByte.cell state (statePtr + DeflateState.status) = DeflateState.INIT_STATE ∧
      PutByte.cell state (statePtr + DeflateState.wrap) = 0 then
    FillWindow.setField state statePtr DeflateState.status DeflateState.BUSY_STATE
  else state

def headerValue (state : Globals) (statePtr : Int) : Int :=
  BV.binaryTotal 32 .shl
    (BV.binaryTotal 32 .add Constants.Z_DEFLATED
      (BV.binaryTotal 32 .shl
        (BV.binaryTotal 32 .sub
          (PutByte.cell state (statePtr + DeflateState.wBits)) 8) 4)) 8

def levelFlags (state : Globals) (statePtr : Int) : Int :=
  if BV.relation 32 .ule Constants.Z_HUFFMAN_ONLY
      (PutByte.cell state (statePtr + DeflateState.strategy)) ∨
      PutByte.cell state (statePtr + DeflateState.level) < 2 then 0
  else if PutByte.cell state (statePtr + DeflateState.level) < 6 then 1
  else if PutByte.cell state (statePtr + DeflateState.level) = 6 then 2
  else 3

def adjustedHeader (state : Globals) (statePtr : Int) : Int :=
  let base := BV.binaryTotal 32 .or (headerValue state statePtr)
    (BV.binaryTotal 32 .shl (levelFlags state statePtr) 6)
  let combined :=
    if PutByte.cell state (statePtr + DeflateState.strstart) ≠ 0 then
      BV.binaryTotal 32 .or base 32
    else base
  BV.binaryTotal 32 .add combined
    (BV.binaryTotal 32 .sub 31 (BV.binaryTotal 32 .urem combined 31))

def HeaderAfterPuts (state : Globals) (statePtr strm : Int) : Globals :=
  let first := PutShortMsb.effect state statePtr (adjustedHeader state statePtr)
  if PutByte.cell first (statePtr + DeflateState.strstart) ≠ 0 then
    let highChecksum := PutByte.cell first (strm + ZStream.adler)
    let high := PutShortMsb.effect first statePtr
      (BV.binaryTotal 32 .lshr highChecksum 16)
    PutShortMsb.effect high statePtr
      (BV.binaryTotal 32 .and (PutByte.cell high (strm + ZStream.adler)) 65535)
  else first

/-- Exact caller-visible state after the zlib header code.  The memory part is
`busy`; the scalar part records the four local assignments performed by the
source before `flush_pending`. -/
def HeaderOperationalBusy (state : Globals) (statePtr strm : Int) : Globals :=
  let afterPuts := HeaderAfterPuts state statePtr strm
  let withAdler := FillWindow.setField afterPuts strm ZStream.adler
    (ReadBuf.value afterPuts 0 0 0)
  let busy := FillWindow.setField withAdler statePtr DeflateState.status
    DeflateState.BUSY_STATE
  ((((busy.setVar "header" (headerValue state statePtr)).setVar
    "level_flags" (levelFlags state statePtr)).setVar
    "header" (adjustedHeader state statePtr)).setVar "checksum" 1)

def ValidationSuccess (state : Globals) (strm : Int) : Globals :=
  (state.setVar "checked" 0).setVar "state_ptr"
    (PutByte.cell state (strm + ZStream.state))

def EntryState (state : Globals) (strm flush : Int) : Globals :=
  LHL.Bench.Clib.Zlib.Deflate.deflate.enter state [strm, flush]

def CoreReady (state : Globals) (strm flush : Int) : Prop :=
  DeflateStateCheck.Ready state strm ∧
    (DeflateStateCheck.result state strm = 0 →
      RegionValid state strm ZStream.size ∧
        let statePtr := PutByte.cell state (strm + ZStream.state)
        RegionValid state statePtr DeflateState.size ∧
          Disjoint strm ZStream.size statePtr DeflateState.size ∧
          strm + ZStream.size ≤ statePtr ∧
          RegionValid state (PutByte.cell state (strm + ZStream.nextOut))
            (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut))) ∧
          (BV.norm 32 (PutByte.cell state (strm + ZStream.availIn)) = 0 ∨
            RegionValid state (PutByte.cell state (strm + ZStream.nextIn))
              (BV.norm 32 (PutByte.cell state (strm + ZStream.availIn)))) ∧
          RegionValid state (PutByte.cell state (statePtr + DeflateState.pendingBuf))
            (PutByte.cell state (statePtr + DeflateState.pendingBufSize)) ∧
          DeflateStored.PendingCursorReady state statePtr ∧
          DeflateHuff.StrategyReady state statePtr flush)

def Post (before after : Globals) (strm flush result : Int) : Prop :=
  FillWindow.MemoryFrame before after ∧
    (Rejected before strm flush →
      result = Constants.Z_STREAM_ERROR ∧ after = before) ∧
    (¬ Rejected before strm flush →
      (result = Constants.Z_OK ∨ result = Constants.Z_STREAM_END ∨
        result = Constants.Z_BUF_ERROR) ∧
      let statePtr := PutByte.cell before (strm + ZStream.state)
      PutByte.cell after (strm + ZStream.totalIn) ≥
          PutByte.cell before (strm + ZStream.totalIn) ∧
        PutByte.cell after (strm + ZStream.totalOut) ≥
          PutByte.cell before (strm + ZStream.totalOut) ∧
        PutByte.cell after (statePtr + DeflateState.strm) = strm ∧
        PutByte.cell after (strm + ZStream.state) = statePtr ∧
        (result = Constants.Z_OK → DeflateSlow.ResumeStructural after statePtr) ∧
        (result = Constants.Z_OK →
          PutByte.cell after (statePtr + DeflateState.status) =
            DeflateState.FINISH_STATE → flush = Constants.Z_FINISH) ∧
        BufferProgress before after strm ∧
        DeflateEnd.Ready after strm ∧
        (result = Constants.Z_STREAM_END → flush = Constants.Z_FINISH ∧
          PutByte.cell after (statePtr + DeflateState.pending) = 0 ∧
          PutByte.cell after (strm + ZStream.availIn) = 0 ∧
          TerminalCodec after strm))

/-- The caller's remaining output allocation, combined with the public stream
counters, covers zlib's conservative bound for the complete original input. -/
def RoundTripBudget (state : Globals) (strm : Int) : Prop :=
  TCB.compressBound
      (PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len") ≤
    PutByte.cell state (strm + ZStream.totalOut) +
      PutByte.cell state (strm + ZStream.availOut) + state.vars "left"

/-- Phase-sensitive output budget at a public driver boundary.  Completed
bytes may attain `compressBound` only after the wrapper footer has been
emitted (`wrap ≤ 0`); while a positive wrapper is still finishing, four bytes
remain reserved for that footer. -/
def RoundTripOutputReady (state : Globals) (strm : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  let original := PutByte.cell state (strm + ZStream.totalIn) +
    PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len"
  0 ≤ original ∧
    0 ≤ PutByte.cell state (statePtr + DeflateState.pending) ∧
    PutByte.cell state (strm + ZStream.totalOut) +
        PutByte.cell state (statePtr + DeflateState.pending) ≤
      TCB.compressBound original ∧
    PutByte.cell state (strm + ZStream.totalOut) <
      TCB.compressBound original ∧
    (PutByte.cell state (statePtr + DeflateState.status) =
          DeflateState.FINISH_STATE ∧
        0 < PutByte.cell state (statePtr + DeflateState.wrap) →
      PutByte.cell state (strm + ZStream.totalOut) +
          PutByte.cell state (statePtr + DeflateState.pending) + 4 ≤
        TCB.compressBound original)

/-- The caller state rules out each of the three accepted-input
`Z_BUF_ERROR` exits in `deflate`: there is exposed output space, an empty
input slice is used only for the final flush, and a finished stream is never
called with residual input. -/
def RoundTripProgressReady (state : Globals) (strm flush : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  0 < PutByte.cell state (strm + ZStream.availOut) ∧
    (PutByte.cell state (strm + ZStream.availIn) = 0 →
      flush = Constants.Z_FINISH) ∧
    (PutByte.cell state (statePtr + DeflateState.status) =
        DeflateState.FINISH_STATE →
      PutByte.cell state (strm + ZStream.availIn) = 0) ∧
    (flush = Constants.Z_FINISH ∨ flush = Constants.Z_NO_FLUSH) ∧
    (PutByte.cell state (statePtr + DeflateState.status) =
        DeflateState.INIT_STATE →
      2 < PutByte.cell state (strm + ZStream.availOut)) ∧
    (flush = Constants.Z_FINISH → state.vars "source_len" = 0)

/-- Facts returned by a nonterminal strong call so the wrapper can refill
and call again without assuming progress. -/
def RoundTripResumeReady (state : Globals) (strm : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  0 < PutByte.cell state (strm + ZStream.availOut) + state.vars "left" ∧
    (PutByte.cell state (statePtr + DeflateState.status) =
        DeflateState.FINISH_STATE →
      PutByte.cell state (strm + ZStream.availIn) = 0) ∧
    DeflateSlow.RoundTripWindow15Ready state strm ∧
    (PutByte.cell state (statePtr + DeflateState.status) =
        DeflateState.INIT_STATE →
      2 < PutByte.cell state (strm + ZStream.availOut)) ∧
    DeflateSlow.RoundTripOutputLayout state strm ∧
    DeflateSlow.RoundTripDefaultConfig state statePtr

/-- A successful round-trip call either remains a normal resumable compressor
state, or has committed the footer and can only drain its remaining pending
bytes.  -/
def RoundTripPhaseReady (state : Globals) (strm flush : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  (RoundTripOutputReady state strm ∧ RoundTripResumeReady state strm) ∨
    (FinishDrainReady state statePtr flush ∧
      DeflateSlow.RoundTripWindow15Ready state strm ∧
      PutByte.cell state (strm + ZStream.totalOut) +
          PutByte.cell state (statePtr + DeflateState.pending) ≤
        TCB.compressBound
          (PutByte.cell state (strm + ZStream.totalIn) +
            PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len"))

def RoundTripDriverBoundary (state : Globals) (strm : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  FillWindow.UInt32 (PutByte.cell state (statePtr + DeflateState.pending)) ∧
    (PutByte.cell state (statePtr + DeflateState.status) =
        DeflateState.FINISH_STATE →
      PutByte.cell state (statePtr + DeflateState.level) ≠ 0 →
      PutByte.cell state (statePtr + DeflateState.symNext) = 0)

/-- The driver boundary is phase-sensitive for the same reason as the public
resume package.  -/
def RoundTripPendingBoundary (state : Globals) (strm flush : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  RoundTripDriverBoundary state strm ∨
    (FinishDrainReady state statePtr flush ∧
      FillWindow.UInt32 (PutByte.cell state (statePtr + DeflateState.pending)))

/-- First-call alternative: -/
def Compress2InitialReady (state : Globals) (statePtr flush : Int) : Prop :=
  DeflateSlow.ResumeStructural state statePtr ∧
    PutByte.cell state (statePtr + DeflateState.status) = DeflateState.INIT_STATE ∧
    FillWindow.PendingBitsQuiescent state statePtr ∧
    InitialHeaderBudget state statePtr ∧
    DeflateSlow.BackendResume (FillWindow.resumeBackendState state statePtr) statePtr flush

def Compress2CallReady (state : Globals) (statePtr flush : Int) : Prop :=
  Compress2InitialReady state statePtr flush ∨
    DeflateSlow.Compress2Resume state statePtr flush

/-- Successful driver returns either retain the full backend package or enter
the terminal footer-drain phase. -/
def PendingDriverResume (state : Globals) (statePtr flush : Int) : Prop :=
  DeflateSlow.Compress2Resume state statePtr flush ∨ FinishDrainReady state statePtr flush

/-- Entry package for a driver call, including the terminal drain-only phase. -/
def PendingCallReady (state : Globals) (statePtr flush : Int) : Prop :=
  Compress2CallReady state statePtr flush ∨ FinishDrainReady state statePtr flush

def CompressReady (state : Globals) (statePtr strm flush : Int) : Prop :=
  if PutByte.cell state (strm + ZStream.availIn) ≠ 0 ∨
      PutByte.cell state (statePtr + DeflateState.lookahead) ≠ 0 ∨
      (flush ≠ Constants.Z_NO_FLUSH ∧
        PutByte.cell state (statePtr + DeflateState.status) ≠
          DeflateState.FINISH_STATE) then
    let resume (spec : ReturnSpec) : Prop :=
      spec.pre [statePtr, flush] state ∧
        ∀ result final, spec.post [statePtr, flush] state result final →
          StrategyContinuationReady final statePtr strm flush result
    if PutByte.cell state (statePtr + DeflateState.level) = 0 then
      resume DeflateStored.spec
    else if PutByte.cell state (statePtr + DeflateState.strategy) =
        Constants.Z_HUFFMAN_ONLY then
      resume DeflateHuff.exactSpec
    else if PutByte.cell state (statePtr + DeflateState.strategy) = Constants.Z_RLE then
      resume DeflateRle.exactSpec
    else if BV.relation 32 .ule
        (PutByte.cell state (statePtr + DeflateState.level)) 3 then
      resume DeflateFast.exactSpec
    else
      resume DeflateSlow.baseSpec
  else FinishReady state statePtr strm flush

def HeaderReady (state : Globals) (statePtr strm flush : Int) : Prop :=
  let started := HeaderStart state statePtr
  if PutByte.cell started (statePtr + DeflateState.status) = DeflateState.INIT_STATE then
    let first := PutShortMsb.effect started statePtr
      (adjustedHeader started statePtr)
    PutShortMsb.Ready started statePtr (adjustedHeader started statePtr) ∧
      (if PutByte.cell first (statePtr + DeflateState.strstart) ≠ 0 then
        let highValue := BV.binaryTotal 32 .lshr
          (PutByte.cell first (strm + ZStream.adler)) 16
        let high := PutShortMsb.effect first statePtr highValue
        PutShortMsb.Ready first statePtr highValue ∧
          PutShortMsb.Ready high statePtr
            (BV.binaryTotal 32 .and
              (PutByte.cell high (strm + ZStream.adler)) 65535)
      else True) ∧
      let afterPuts := HeaderAfterPuts started statePtr strm
      Adler32.Ready afterPuts 0 0 0 ∧
        let withAdler := FillWindow.setField afterPuts strm ZStream.adler
          (ReadBuf.value afterPuts 0 0 0)
        RegionValid afterPuts (strm + ZStream.adler) 1 ∧
          RegionValid withAdler (statePtr + DeflateState.status) 1 ∧
          let busy := FillWindow.setField withAdler statePtr DeflateState.status
            DeflateState.BUSY_STATE
          let operationalBusy := HeaderOperationalBusy started statePtr strm
          FlushPending.Ready operationalBusy strm ∧
            let flushed := FlushPending.effect busy strm
            let operationalFlushed := FlushPending.effect operationalBusy strm
            PublicProgress state flushed statePtr strm ∧
              if PutByte.cell operationalFlushed
                  (statePtr + DeflateState.pending) ≠ 0 then
                RegionValid operationalFlushed
                  (statePtr + DeflateState.lastFlush) 1
              else CompressReady operationalFlushed statePtr strm flush
  else CompressReady started statePtr strm flush

def FlushExistingReady (state : Globals) (statePtr strm flush : Int) : Prop :=
  RegionValid state (statePtr + DeflateState.lastFlush) 1 ∧
    let oldFlush := PutByte.cell state (statePtr + DeflateState.lastFlush)
    let updated := FillWindow.setField state statePtr DeflateState.lastFlush flush
    if PutByte.cell updated (statePtr + DeflateState.pending) ≠ 0 then
      FlushPending.Ready updated strm ∧
        let flushed := FlushPending.effect updated strm
        PublicProgress updated flushed statePtr strm ∧
          if PutByte.cell flushed (strm + ZStream.availOut) = 0 then
            RegionValid flushed (statePtr + DeflateState.lastFlush) 1
          else if PutByte.cell flushed (statePtr + DeflateState.status) =
                DeflateState.FINISH_STATE ∧
              PutByte.cell flushed (strm + ZStream.availIn) ≠ 0 then
            True
          else HeaderReady (flushed.setVar "old_flush" oldFlush)
            statePtr strm flush
    else
      let flushRank := if 4 < flush then flush * 2 - 9 else flush * 2
      let oldRank := if 4 < oldFlush then oldFlush * 2 - 9 else oldFlush * 2
      if PutByte.cell updated (strm + ZStream.availIn) = 0 ∧ flushRank ≤ oldRank ∧
          flush ≠ Constants.Z_FINISH then True
      else if PutByte.cell updated (statePtr + DeflateState.status) =
            DeflateState.FINISH_STATE ∧
          PutByte.cell updated (strm + ZStream.availIn) ≠ 0 then True
      else
        HeaderReady
          (((updated.setVar "old_flush" oldFlush).setVar "flush_rank" flushRank).setVar
            "old_rank" oldRank)
          statePtr strm flush

def DriverSafety (state : Globals) (strm flush : Int) : Prop :=
  DeflateStateCheck.result state strm = 0 →
    let statePtr := PutByte.cell state (strm + ZStream.state)
    ¬ Rejected state strm flush →
      FlushExistingReady
        (ValidationSuccess (EntryState state strm flush) strm)
        statePtr strm flush

def Ready (state : Globals) (strm flush : Int) : Prop :=
  CoreReady state strm flush ∧ DriverSafety state strm flush

/-- Credit carried by every successful round-trip driver call.  Before the
footer is committed, the complete produced-byte potential is strictly below
`compressBound`.  Once the footer has been committed, equality is permitted;
-/
structure RoundTripCallCreditReady (state : Globals) (statePtr : Int) : Prop where
  credit : DeflateSlow.RoundTripCreditReady state statePtr
  terminalOrStrict :
    (PutByte.cell state (statePtr + DeflateState.status) = DeflateState.FINISH_STATE ∧
        PutByte.cell state (statePtr + DeflateState.wrap) ≤ 0) ∨
      (let strm := PutByte.cell state (statePtr + DeflateState.strm)
       PutByte.cell state (strm + ZStream.totalOut) +
            PutByte.cell state
              (PutByte.cell state (strm + ZStream.state) + DeflateState.pending) +
            DeflateSlow.roundTripBufferedByteCredit state statePtr <
        TCB.compressBound
          (PutByte.cell state (strm + ZStream.totalIn) +
            PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len"))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate.DeflateDriverBoundary
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Entry package for the next canonical driver call.  -/
abbrev PendingCallReady := IntermediateSpecs.Deflate.PendingCallReady
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate.DeflateDriverBoundary
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Before the header it records the exact initialized zlib
configuration.  Afterwards it records the immutable encoded no-dictionary bit,
instead of the mutable `wrap` field (which is negated when the footer is
emitted).  The alternatives are separated by the observable header length, so
an execution cannot later reinterpret an emitted header as an initial state. -/
def PhaseFormatReady (state : Globals) (strm : Int) (phase : DeflateSlow.ProducerPhase) :
    Prop :=
  phase = .open →
    let statePtr := PutByte.cell state (strm + ZStream.state)
    (PutByte.cell state (statePtr + DeflateState.status) = DeflateState.INIT_STATE ∧
        PutByte.cell state (statePtr + DeflateState.wrap) = 1 ∧
        PutByte.cell state (statePtr + DeflateState.wBits) = 15 ∧
        PutByte.cell state (statePtr + DeflateState.strstart) = 0 ∧
        (DeflateSlow.logicalOutput state strm).length < 2) ∨
      (2 ≤ (DeflateSlow.logicalOutput state strm).length ∧
        BV.binaryTotal 32 .and ((DeflateSlow.logicalOutput state strm).getD 1 0) 32 = 0)

/-- Keeping this as a sibling of
`ProducerState` avoids making purely semantic history transports depend on
implementation memory. -/
structure DeflateCodec.ProducerCallState (state : Globals) (strm : Int)
    (phase : DeflateSlow.ProducerPhase) : Prop where
  history : DeflateSlow.ProducerState state strm phase
  bitBufferCanonical : DeflateSlow.PendingBitBufferCanonical state
    (PutByte.cell state (strm + ZStream.state))
  /-- The wrapper format holds in every phase: once the header is emitted
  its no-dictionary bit is immutable, and before it the initialized
  configuration is recorded.  (A phase-conditional format would leave a
  sealed state with no format information, from which a later open exit
  could not be justified.) -/
  formatReady : PhaseFormatReady state strm .open

/-- Persistent level-zero producer cursor.

Before the first driver
header the left disjunct records the initialization phase; at every reachable
stored dispatch the right disjunct supplies the published zlib header.  The
other two equations identify the semantic end cursor and the exact
uncommitted stored backlog. -/
structure LevelZeroProducerState (state : Globals) (strm statePtr : Int) : Type
    where
  witness : DeflateSlow.ProducerHistoryWitness state strm false
  stateLink : PutByte.cell state (strm + ZStream.state) = statePtr
  bitBufferCanonical : DeflateSlow.PendingBitBufferCanonical state statePtr
  bitQuiescent : FillWindow.PendingBitsQuiescent state statePtr
  levelZero : PutByte.cell state (statePtr + DeflateState.level) = 0
  headerBoundary :
    PutByte.cell state (statePtr + DeflateState.status) = DeflateState.INIT_STATE ∨
      2 ≤ (DeflateSlow.logicalOutput state strm).length
  formatReady : PhaseFormatReady state strm .open
  finishAtEnd : witness.finish = (DeflateSlow.continuation state strm).bits.length
  consumedBacklog :
    LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.intsToNats (DeflateSlow.consumedInput state strm) =
      witness.plain ++ LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.intsToNats
        (DeflateStored.backlog state statePtr)
  backlogValid : RegionValid state
    (DeflateStored.field state statePtr DeflateState.window +
      DeflateStored.field state statePtr DeflateState.blockStart)
    (DeflateStored.backlogLength state statePtr)
  backlogAfterStream : strm + ZStream.size ≤
    DeflateStored.field state statePtr DeflateState.window +
      DeflateStored.field state statePtr DeflateState.blockStart

/-- The zero arm carries the exact one. -/
def ProducerBackendCursor (state : Globals) (strm : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  PutByte.cell state (statePtr + DeflateState.level) ≠ 0 ∨
    Nonempty (LevelZeroProducerState state strm statePtr) ∨
      PutByte.cell state (statePtr + DeflateState.status) = DeflateState.FINISH_STATE

/-- Cumulative semantic progress of one public call.  -/
structure CodecProgress (before after : Globals) (strm result : Int) : Prop where
  inputBase : DeflateSlow.inputBase after strm = DeflateSlow.inputBase before strm
  outputBase : DeflateSlow.outputBase after strm = DeflateSlow.outputBase before strm
  inputExtended : ∃ newlyConsumed,
    DeflateSlow.consumedInput after strm = DeflateSlow.consumedInput before strm ++ newlyConsumed
  outputExtended : ∃ newlyProduced,
    DeflateSlow.publicOutput after strm = DeflateSlow.publicOutput before strm ++ newlyProduced
  history : ∃ beforePhase afterPhase,
      DeflateSlow.ProducerState before strm beforePhase ∧
      DeflateSlow.ProducerState after strm afterPhase ∧
      DeflateSlow.ProducerPhase.Advances beforePhase afterPhase ∧
      (result = Constants.Z_STREAM_END ↔ afterPhase = .done)

structure CanonicalCodecProgress (before after : Globals) (strm result : Int) :
    Prop extends CodecProgress before after strm result where
  bitBufferCanonical : DeflateSlow.PendingBitBufferCanonical after
    (PutByte.cell after (strm + ZStream.state))
  /-- A level-zero call preserves the exact stored-backend cursor.  -/
  producerCursor : ProducerBackendCursor before strm →
    result = Constants.Z_OK → ProducerBackendCursor after strm
  callHistory : ∃ beforePhase afterPhase,
    DeflateSlow.ProducerState before strm beforePhase ∧
      DeflateCodec.ProducerCallState after strm afterPhase ∧
      DeflateSlow.ProducerPhase.Advances beforePhase afterPhase ∧
      (result = Constants.Z_STREAM_END ↔ afterPhase = .done)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants LHL.Bench.Clib.Zlib.TCB
/-- The caller-owned buffer frame at a round-trip `deflate` call: some
`BufferView` of the stream (disjoint source and destination below `strm`,
balanced counters) and a nonnegative consumed-input count.  Every
`BufferView` is a `BufferProgress` argument of the canonical post, so this
frame turns the post's buffer progress into caller-level balances. -/
def RoundTripCallFrame (state : Globals) (strm : Int) : Prop :=
  0 ≤ PutByte.cell state (strm + ZStream.totalIn) ∧
    ∃ origin source sourceLength dest capacity inputRemaining outputRemaining,
      IntermediateSpecs.DeflateSlow.BufferView origin state strm source sourceLength
        dest capacity inputRemaining outputRemaining

def maxChunk : Int := 4294967295

def refillAmount (remaining : Int) : Int :=
  if maxChunk < remaining then maxChunk else remaining

def refill (state : Globals) (stream : Int) (remainingName : GVar)
    (availableOffset : Int) : Globals :=
  if PutByte.cell state (stream + availableOffset) = 0 then
    let amount := refillAmount (state.vars remainingName)
    (PutByte.setCell state (stream + availableOffset) amount).setVar remainingName
      (state.vars remainingName - amount)
  else state

def refillInput (state : Globals) (stream : Int) : Globals :=
  refill state stream "source_len" ZStream.availIn

def refillOutput (state : Globals) (stream : Int) : Globals :=
  refill state stream "left" ZStream.availOut

/-- Exact state transformation of the translated `feedBuffers` command. -/
def afterFeedBuffers (state : Globals) (stream : Int) : Globals :=
  refillInput (refillOutput state stream) stream

def selectedFlush (state : Globals) : Int :=
  if state.vars "source_len" ≠ 0 then Z_NO_FLUSH else Z_FINISH

/-- The exact public-call state selected by the one-buffer wrapper.  This
name is exported so a strengthened deflate contract can state its same-run
next-call evidence without reimplementing the caller's two refills. -/
def producerSelectedState (state : Globals) (stream : Int) : Globals :=
  let fed := afterFeedBuffers state stream
  let flush := selectedFlush fed
  fed.setVar "flush" flush

/-- Flush argument paired with `producerSelectedState`. -/
def producerSelectedFlush (state : Globals) (stream : Int) : Int :=
  selectedFlush (afterFeedBuffers state stream)

/-- Phase-indexed semantic producer evidence at one concrete `deflate` call
site.  The phase is existential because a successful call may leave either an
open block or an already sealed final block. -/
def Compress2.ProducerCallState (state : Globals) (strm : Int) : Prop :=
  ∃ phase, IntermediateSpecs.Deflate.DeflateCodec.ProducerCallState state strm phase
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def payloadLength (history : DeflateSlow.ProducerHistoryWitness state strm true) :
    Nat :=
  (history.finish + 7) / 8
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants LHL.Bench.Clib.Zlib.TCB
def RoundTripCallStructure (state : Globals) (strm flush : Int) : Prop :=
  IntermediateSpecs.Deflate.CoreReady state strm flush ∧
    IntermediateSpecs.Deflate.PendingCallReady state
      (PutByte.cell state (strm + ZStream.state)) flush ∧
    PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.strm) =
      strm ∧
    IntermediateSpecs.Deflate.RoundTripBudget state strm ∧
    IntermediateSpecs.Deflate.RoundTripOutputReady state strm ∧
    IntermediateSpecs.Deflate.RoundTripCallCreditReady state
      (PutByte.cell state (strm + ZStream.state)) ∧
    IntermediateSpecs.Deflate.RoundTripProgressReady state strm flush ∧
    IntermediateSpecs.DeflateSlow.RoundTripWindow15Ready state strm ∧
    IntermediateSpecs.DeflateSlow.RoundTripOutputLayout state strm ∧
    IntermediateSpecs.DeflateSlow.RoundTripDefaultConfig state
      (PutByte.cell state (strm + ZStream.state)) ∧
    IntermediateSpecs.Deflate.RoundTripPendingBoundary state strm flush ∧
    IntermediateSpecs.Deflate.RoundTripCallFrame state strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The ordinary public `spec` remains the documented API contract. -/
def RoundTripPost (before after : Globals) (strm flush result : Int) : Prop :=
  Post before after strm flush result ∧
    (GenBitlen.ArenaReady before → GenBitlen.ArenaReady after) ∧
    (result = Constants.Z_OK →
      PendingDriverResume after (PutByte.cell before (strm + ZStream.state)) flush) ∧
    (result = Constants.Z_OK →
      RoundTripPendingBoundary after strm flush) ∧
    (result = Constants.Z_OK ∨ result = Constants.Z_STREAM_END) ∧
    (result = Constants.Z_OK → RoundTripPhaseReady after strm flush) ∧
    (result = Constants.Z_OK →
      RoundTripCallCreditReady after (PutByte.cell after (strm + ZStream.state))) ∧
    (result = Constants.Z_OK →
      DeflateSlow.RoundTripDefaultConfig after (PutByte.cell after (strm + ZStream.state))) ∧
    (result = Constants.Z_OK → DeflateSlow.RoundTripOutputLayout after strm) ∧
    (result = Constants.Z_STREAM_END →
      IntermediateSpecs.Inflate.Window15Encoded
        (region after (DeflateSlow.outputBase after strm)
          (PutByte.cell after (strm + ZStream.totalOut))))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Complete wrapper bytes as observed by the producer, including bytes
which are still in zlib's pending buffer. -/
def sealedEncodedNats (state : Globals) (strm : Int) : List Nat :=
  IntermediateSpecs.DeflateSlow.intsToNats (IntermediateSpecs.DeflateSlow.logicalOutput state strm)

/-- Footer observations at the sealed producer boundary.  This is the
pending-aware analogue of `SourceFacts`: it is meaningful before the pending
suffix has been copied to public output. -/
structure SealedSourceFacts (state : Globals) (strm : Int)
    (history : IntermediateSpecs.DeflateSlow.ProducerHistoryWitness
      state strm true) : Prop where
  bufferedBitsZero : PutByte.cell state
    (PutByte.cell state (strm + ZStream.state) + DeflateState.biValid) = 0
  exactLength : (sealedEncodedNats state strm).length =
    2 + IntermediateSpecs.Deflate.payloadLength history + 4
  cmf : (sealedEncodedNats state strm).getD 0 0 = 120
  flg : (sealedEncodedNats state strm).getD 1 0 = 156
  checksum :
    ZlibFormat.adler32 history.plain =
      let trailer := (sealedEncodedNats state strm).drop
        (2 + IntermediateSpecs.Deflate.payloadLength history)
      trailer.getD 0 0 * 16777216 + trailer.getD 1 0 * 65536 +
        trailer.getD 2 0 * 256 + trailer.getD 3 0

def sealedSource (state : Globals) (strm : Int) : Prop :=
  ∃ history : IntermediateSpecs.DeflateSlow.ProducerHistoryWitness
      state strm true,
    SealedSourceFacts state strm history

structure TerminalDrainFacts (state : Globals) (statePtr strm : Int) : Prop where
  source : sealedSource state strm
  inputEmpty : PutByte.cell state (strm + ZStream.availIn) = 0
  /-- Audit repair R3: the unconditional bound has no `+ 1`.  A real
  `compress2` run may end with `total_out = compressBound`. -/
  outputBound : PutByte.cell state (strm + ZStream.totalOut) +
      PutByte.cell state (statePtr + DeflateState.pending) ≤
    TCB.compressBound
      (PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len")
  /-- Above the 32-bit chunk cutoff the seven-byte margin gives the `+ 1`. -/
  outputSlackLarge : 4294967295 < TCB.compressBound
      (PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len") →
    PutByte.cell state (strm + ZStream.totalOut) +
      PutByte.cell state (statePtr + DeflateState.pending) + 1 ≤
    TCB.compressBound
      (PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len")

/-- The `compress2` refill amount of `avail_out`: `min(left, 2^32 - 1)`. -/
def footerRefillAmount (remaining : Int) : Int :=
  if (4294967295 : Int) < remaining then 4294967295 else remaining

/-- The caller-visible output and input frame inside a `deflate` call: the
public output prefix and the consumed input prefix are valid regions below
the stream record, and the consumed input is disjoint from the current output
slice.  -/
structure FooterOutputFrame (state : Globals) (strm : Int) : Prop where
  publicValid : RegionValid state (IntermediateSpecs.DeflateSlow.outputBase state strm)
    (PutByte.cell state (strm + ZStream.totalOut))
  publicBeforeStream : IntermediateSpecs.DeflateSlow.outputBase state strm +
    PutByte.cell state (strm + ZStream.totalOut) ≤ strm
  inputValid : RegionValid state (IntermediateSpecs.DeflateSlow.inputBase state strm)
    (PutByte.cell state (strm + ZStream.totalIn))
  inputBeforeStream : IntermediateSpecs.DeflateSlow.inputBase state strm +
    PutByte.cell state (strm + ZStream.totalIn) ≤ strm
  inputOutput : Disjoint (IntermediateSpecs.DeflateSlow.inputBase state strm)
    (PutByte.cell state (strm + ZStream.totalIn))
    (PutByte.cell state (strm + ZStream.nextOut))
    (PutByte.cell state (strm + ZStream.availOut))

/-- The driver facts at a `flush_pending` or a footer write inside a
`deflate` call: the strategy and structural packages of the driver, quiescent
bit buffer, the stream/state links, a 32-bit pending count, and the
caller-visible frame.  They make `flush_pending` a copy from the pending
suffix into the output slice. -/
structure FooterFlushReady (state : Globals) (statePtr strm : Int) : Prop where
  strategy : ∃ flush, DeflateHuff.StrategyReady state statePtr flush
  structural : IntermediateSpecs.DeflateSlow.ResumeStructural state statePtr
  quiescent : IntermediateSpecs.FillWindow.PendingBitsQuiescent state statePtr
  backpointer : PutByte.cell state (statePtr + DeflateState.strm) = strm
  stateLink : PutByte.cell state (strm + ZStream.state) = statePtr
  pending : FillWindow.UInt32 (PutByte.cell state (statePtr + DeflateState.pending))
  frame : FooterOutputFrame state strm

/-- One caller-visible step which does not write the footer. -/
inductive FooterStep (statePtr strm : Int) : Globals → Globals → Prop where
  /-- Variable-only step: same arrays, same `source_len`, same `left`. -/
  | vars {s t : Globals} (arrays : t.arrs = s.arrs)
      (sourceLength : t.vars "source_len" = s.vars "source_len")
      (left : t.vars "left" = s.vars "left") :
      FooterStep statePtr strm s t
  /-- A `last_flush` write. -/
  | lastFlush (s : Globals) (value : Int) :
      FooterStep statePtr strm s
        (IntermediateSpecs.FillWindow.setField s statePtr DeflateState.lastFlush
          value)
  /-- A pending flush inside a `deflate` call, at a state with the driver
  facts (audit repair: an arbitrary `flush_pending` may alias the stream
  record). -/
  | flush (s : Globals) (ready : FooterFlushReady s statePtr strm) :
      FooterStep statePtr strm s (FlushPending.effect s strm)
  /-- The `compress2` input refill, moving `amount` from `source_len` to an
  empty `avail_in`. -/
  | refillIn (s : Globals) (amount : Int)
      (empty : PutByte.cell s (strm + ZStream.availIn) = 0) :
      FooterStep statePtr strm s
        ((PutByte.setCell s (strm + ZStream.availIn) amount).setVar "source_len"
          (s.vars "source_len" - amount))
  /-- The `compress2` output refill of an empty `avail_out`: the model
  amount `footerRefillAmount left` moves from `left` to `avail_out`. -/
  | refillOut (s : Globals)
      (empty : PutByte.cell s (strm + ZStream.availOut) = 0) :
      FooterStep statePtr strm s
        ((PutByte.setCell s (strm + ZStream.availOut)
            (footerRefillAmount (s.vars "left"))).setVar "left"
          (s.vars "left" - footerRefillAmount (s.vars "left")))

/-- Reflexive-transitive closure of `FooterStep`. -/
inductive FooterReach (statePtr strm : Int) : Globals → Globals → Prop where
  | refl (s : Globals) : FooterReach statePtr strm s s
  | tail {s t u : Globals} (reach : FooterReach statePtr strm s t)
      (step : FooterStep statePtr strm t u) : FooterReach statePtr strm s u

/-- Facts of a state at which the driver writes the footer: `FINISH_STATE`,
`wrap > 0`, no input left, and an empty pending buffer (C: the footer is
written only after `flush_pending` left `avail_out != 0`, or with nothing
pending). -/
structure FooterCallFacts (state : Globals) (statePtr strm : Int) : Prop where
  finished : PutByte.cell state (statePtr + DeflateState.status) =
    DeflateState.FINISH_STATE
  wrapPositive : 0 < PutByte.cell state (statePtr + DeflateState.wrap)
  inputEmpty : PutByte.cell state (strm + ZStream.availIn) = 0
  pendingZero : PutByte.cell state (statePtr + DeflateState.pending) = 0
  /-- The driver facts at the footer write (audit repair: the footer's
  `flush_pending` needs the output slice). -/
  ready : FooterFlushReady state statePtr strm

/-- The facts after a footer write: the sealed source, no input left, and
the output accounting of `TerminalDrainFacts` (audit repair R3: the bound
without `+ 1`, and the `+ 1` above the 32-bit chunk cutoff).  The same
fields as `TerminalDrainFacts`. -/
structure FooterDrainFacts (state : Globals) (statePtr strm : Int) : Prop where
  source : sealedSource state strm
  inputEmpty : PutByte.cell state (strm + ZStream.availIn) = 0
  outputBound : PutByte.cell state (strm + ZStream.totalOut) +
      PutByte.cell state (statePtr + DeflateState.pending) ≤
    TCB.compressBound
      (PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len")
  outputSlackLarge : 4294967295 < TCB.compressBound
      (PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len") →
    PutByte.cell state (strm + ZStream.totalOut) +
      PutByte.cell state (statePtr + DeflateState.pending) + 1 ≤
    TCB.compressBound
      (PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len")

/-- Cross-call source phase of a pending footer: for every state reached by
footer-preserving steps at which the footer is written, the footer writes
produce the footer drain facts. -/
structure TerminalWrapperCallReady (state : Globals) (statePtr strm : Int) :
    Prop where
  footer : ∀ {reached : Globals}, FooterReach statePtr strm state reached →
    FooterCallFacts reached statePtr strm →
    FooterDrainFacts
      (IntermediateSpecs.Deflate.FinishEffect reached statePtr strm) statePtr strm

/-- Phase-indexed terminal source carried by consecutive driver calls.  -/
structure TerminalCallSourceReady (state : Globals) (statePtr strm : Int) : Prop
    where
  footer : PutByte.cell state (statePtr + DeflateState.status) =
      DeflateState.FINISH_STATE →
    0 < PutByte.cell state (statePtr + DeflateState.wrap) →
    TerminalWrapperCallReady state statePtr strm
  drain : PutByte.cell state (statePtr + DeflateState.status) =
      DeflateState.FINISH_STATE →
    PutByte.cell state (statePtr + DeflateState.wrap) ≤ 0 →
    TerminalDrainFacts state statePtr strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Minimal call-boundary package for a producer which may already be in the
footer or drain phase.  The raw pending bound is valid in every phase.  The
same-run source observation is vacuous before `FINISH_STATE`, describes the
footer continuation while `wrap > 0`, and retains the sealed source once
`wrap ≤ 0`.  In particular this package does not assert `FinishSymbolReady`
for an arbitrary small-output suspension. -/
structure PhaseAwarePendingSafety
    (state : Globals) (strm flush : Int) : Prop where
  pending : IntermediateSpecs.DeflateSlow.DriverPendingUInt32 state
    (PutByte.cell state (strm + ZStream.state))
  source : IntermediateSpecs.Deflate.TerminalCallSourceReady state
    (PutByte.cell state (strm + ZStream.state)) strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
structure PhaseAwareProducerPost (before after : Globals)
    (strm flush result : Int) : Prop where
  canonical : IntermediateSpecs.Deflate.Post before after strm flush result
  resumed : result = Constants.Z_OK →
    IntermediateSpecs.Deflate.PendingDriverResume after
      (PutByte.cell before (strm + ZStream.state)) flush
  pending : result = Constants.Z_OK →
    IntermediateSpecs.DeflateSlow.DriverPendingUInt32 after
      (PutByte.cell before (strm + ZStream.state))
  sourceLength : after.vars "source_len" = before.vars "source_len"
  codecProgress : IntermediateSpecs.Deflate.CanonicalCodecProgress before
    after strm result
  nextPhase : result = Constants.Z_OK →
    IntermediateSpecs.Deflate.PhaseAwarePendingSafety
      (IntermediateSpecs.Deflate.producerSelectedState
        (after.setVar "err" result) strm)
      strm
      (IntermediateSpecs.Deflate.producerSelectedFlush
        (after.setVar "err" result) strm)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- A negative `block_start` only after a slide over a long block. -/
def SlideSpan (state : Globals) (statePtr wsize : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.blockStart) < 0 →
    wsize - 261 ≤ PutByte.cell state (statePtr + DeflateState.strstart) -
      PutByte.cell state (statePtr + DeflateState.blockStart)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def recordCount (state : Globals) (statePtr : Int) : Nat :=
  (PutByte.cell state (statePtr + DeflateState.symNext)).toNat / 3
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- zlib's `TOO_FAR` rule on one buffered record: a match of length 3 has
distance at most 4096. -/
def RecordTooFar (state : Globals) (statePtr : Int) (ordinal : Nat) : Prop :=
  let index := 3 * Int.ofNat ordinal
  CompressFixedBlock.symbolDistance state statePtr index ≠ 0 →
    CompressFixedBlock.symbolLiteral state statePtr index = 0 →
      CompressFixedBlock.symbolDistance state statePtr index ≤ 4096

/-- `TOO_FAR` on every buffered record. -/
def RecordsTooFar (state : Globals) (statePtr : Int) : Prop :=
  ∀ ordinal, ordinal < recordCount state statePtr →
    RecordTooFar state statePtr ordinal
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The distance the lazy
parser will tally, `strstart - 1 - match_start`, is at most 4096 for a match
of length 3.  (`findCurrentEffect` first copies the current match into the
previous-match fields; `strstart` then still names the next position.) -/
def HeadTooFar (state : Globals) (statePtr : Int) : Prop :=
  BV.binaryTotal 32 .sub (PutByte.cell state (statePtr + DeflateState.matchLength)) 3 =
      0 →
    BV.binaryTotal 32 .sub
        (BV.binaryTotal 32 .sub
          (PutByte.cell state (statePtr + DeflateState.strstart)) 1)
        (PutByte.cell state (statePtr + DeflateState.matchStart)) ≤ 4096
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- An empty pending buffer has its output cursor at the buffer start. -/
def PendingCanonical (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.pending) = 0 →
    PutByte.cell state (statePtr + DeflateState.pendingOut) =
      PutByte.cell state (statePtr + DeflateState.pendingBuf)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The cross-call part of the slow entry facts: what the backend resume
predicate does not already carry. -/
structure SlowCompanion (state : Globals) (statePtr : Int) : Prop where
  span : SlideSpan state statePtr 32768
  head : HeadTooFar state statePtr
  records : RecordsTooFar state statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The extra premise carried by the phase: the companion at the caller's
deflate state. -/
def CallerCompanion (caller : Globals) (strm _flush : Int) : Prop :=
  SlowCompanion caller (PutByte.cell caller (strm + ZStream.state))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Audit repair R3 for a drain state: the output bound without `+ 1`, and
the `+ 1` above the 32-bit chunk cutoff. -/
def DrainOutputSlack (after : Globals) (strm : Int) : Prop :=
  PutByte.cell after (strm + ZStream.totalOut) +
        PutByte.cell after
          (PutByte.cell after (strm + ZStream.state) + DeflateState.pending) ≤
      TCB.compressBound
        (PutByte.cell after (strm + ZStream.totalIn) +
          PutByte.cell after (strm + ZStream.availIn) + after.vars "source_len") ∧
    (4294967295 < TCB.compressBound
        (PutByte.cell after (strm + ZStream.totalIn) +
          PutByte.cell after (strm + ZStream.availIn) + after.vars "source_len") →
      PutByte.cell after (strm + ZStream.totalOut) +
          PutByte.cell after
            (PutByte.cell after (strm + ZStream.state) + DeflateState.pending) + 1 ≤
        TCB.compressBound
          (PutByte.cell after (strm + ZStream.totalIn) +
            PutByte.cell after (strm + ZStream.availIn) + after.vars "source_len"))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
attribute [local irreducible] LHL.Bench.Clib.Zlib.IntermediateSpecs.FlushPending.effect LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate.FinishEffect

/-- Below `FINISH_STATE` and past
`INIT_STATE`, `wrap > 0`. -/
def WrapActive (state : Globals) (strm : Int) : Prop :=
  PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) ≠
      DeflateState.INIT_STATE →
    PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) ≠
      DeflateState.FINISH_STATE →
    0 < PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.wrap)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def Extra9 (caller : Globals) (strm flush : Int) : Prop :=
  CallerCompanion caller strm flush ∧ WrapActive caller strm ∧
    IntermediateSpecs.Deflate.PendingCanonical caller
      (PutByte.cell caller (strm + ZStream.state))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
variable (Carry : Globals → Int → Prop)

/-- The caller premise: -/
def ExtraC (caller : Globals) (strm flush : Int) : Prop :=
  Extra9 caller strm flush ∧ Carry caller strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
variable (Carry : Globals → Int → Prop)

/-- The caller premise at the returned state of a `Z_OK` call. -/
def ExtraOkC (_before after : Globals) (strm flush result : Int) : Prop :=
  result = Constants.Z_OK → ExtraC Carry after strm flush
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants LHL.Bench.Clib.Zlib.TCB
/-- Reset values of the first `deflate` call that a caller-chosen phase may
read.  They are the public part of
the private `InitialBackendFacts`.  `InitialCellFacts` is the memory-only
part (preserved by variable stores); `InitialPhaseFacts` adds the R3 output
chunk fact, which reads the caller variable `left`. -/
structure InitialCellFacts (state : Globals) (statePtr : Int) : Prop where
  blockStartZero : PutByte.cell state (statePtr + DeflateState.blockStart) = 0
  matchLengthTwo : PutByte.cell state (statePtr + DeflateState.matchLength) = 2
  symNextZero : PutByte.cell state (statePtr + DeflateState.symNext) = 0
  strstartZero : PutByte.cell state (statePtr + DeflateState.strstart) = 0
  lookaheadZero : PutByte.cell state (statePtr + DeflateState.lookahead) = 0
  matchAvailableZero : PutByte.cell state (statePtr + DeflateState.matchAvailable) = 0
  totalInZero : PutByte.cell state
    (PutByte.cell state (statePtr + DeflateState.strm) + ZStream.totalIn) = 0
  totalOutZero : PutByte.cell state
    (PutByte.cell state (statePtr + DeflateState.strm) + ZStream.totalOut) = 0
  adlerOne : PutByte.cell state
    (PutByte.cell state (statePtr + DeflateState.strm) + ZStream.adler) = 1
  biBufZero : PutByte.cell state (statePtr + DeflateState.biBuf) = 0
  biValidZero : PutByte.cell state (statePtr + DeflateState.biValid) = 0
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
open LHL.Bench.Clib.Zlib.ZlibFormat
/-- The `len` bytes at position `p` of the consumed input `C` repeat the
bytes at distance `d`. -/
def HistMatch (C : List Nat) (p d len : Nat) : Prop :=
  1 ≤ d ∧ d ≤ p ∧ p + len ≤ C.length ∧
    ∀ i, i < len → C.getD (p - d + i) 0 = C.getD (p + i) 0

/-- `live` (the window prefix `[0, strstart + lookahead)`) holds bytes and is
a suffix of the consumed input. -/
def LiveSuffix (live : List Int) (C : List Nat) : Prop :=
  ByteString live ∧ ∃ pre, C = pre ++ IntermediateSpecs.DeflateSlow.intsToNats live
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The live window footprint `window[0, strstart + lookahead)`. -/
def live (state : Globals) (statePtr : Int) : List Int :=
  region state (FillWindow.field state statePtr DeflateState.window)
    (FillWindow.field state statePtr DeflateState.strstart +
      FillWindow.field state statePtr DeflateState.lookahead)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The stream that the state of `strm` points back to,
`strm->state->strm`.  Stating the carried fact through it lets the first
call establish it from `InitialPhaseFacts`, which is indexed by the state
pointer only. -/
def backStream (state : Globals) (strm : Int) : Int :=
  PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.strm)

/-- The wrapper fact carried by the `compress2` caller of `deflate`:
`adler` is the Adler-32 of the consumed input
(`DeflateCodec.consumedInput`, the `total_in` bytes before `next_in`) and,
past INIT, `wrap ≤ 1` (so that at a dispatch, where `0 < wrap`, `read_buf`
folds the input into `adler`), at INIT nothing is consumed yet
(`total_in = 0`, so that the header's `adler = adler32(0, Z_NULL, 0)` is the
Adler-32 of the consumed input), and
after the INIT header the logical output starts with the zlib header
`0x78 0x9c`.  Both are read at `backStream state strm`. -/
def WrapperCarry (state : Globals) (strm : Int) : Prop :=
  (PutByte.cell state (backStream state strm + ZStream.adler) =
      Int.ofNat (ZlibFormat.adler32 (IntermediateSpecs.DeflateSlow.intsToNats
        (IntermediateSpecs.DeflateSlow.consumedInput state
          (backStream state strm)))) ∧
    ((PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) ≠
        DeflateState.INIT_STATE →
      PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.wrap) ≤
        1) ∧
      (PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) =
          DeflateState.INIT_STATE →
        PutByte.cell state (backStream state strm + ZStream.totalIn) = 0))) ∧
    (PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) ≠
        DeflateState.INIT_STATE →
      ∃ rest : List Nat,
        IntermediateSpecs.DeflateSlow.intsToNats
            (IntermediateSpecs.DeflateSlow.logicalOutput state
              (backStream state strm)) =
          [120, 156] ++ rest)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The consumed input as bytes: the functional model of the source. -/
abbrev consumed (state : Globals) (strm : Int) : List Nat :=
  IntermediateSpecs.DeflateSlow.intsToNats (DeflateSlow.consumedInput state strm)

/-- `StrategyHistory` whose payload ends at `cut` instead of `strstart`.
At a lazy head `cut = strstart - lag`; `cut = strstart` is exactly
`StrategyHistory` (`toStrategy`, `ofStrategy`). -/
structure LazyHistory (state : Globals) (statePtr cut : Int) where
  producer : DeflateSlow.ProducerHistoryWitness state
    (DeflateSlow.TrFlushBlockCodec.stream state statePtr) false
  finishAtEnd : producer.finish = (DeflateSlow.codecBits state statePtr).length
  tokens : List IntermediateSpecs.DeflateSlow.LzToken
  next : List Nat
  buffered : DeflateSlow.BufferedTokens state statePtr tokens
  expands : IntermediateSpecs.DeflateSlow.expandTokens tokens producer.plain = some next
  consumedPrefix : ∃ uncommitted,
    IntermediateSpecs.DeflateSlow.intsToNats
        (DeflateSlow.consumedInput state (DeflateSlow.TrFlushBlockCodec.stream state statePtr)) =
      next ++ uncommitted
  payload : List Nat
  nextEq : next = producer.plain ++ payload
  payloadLength : Int.ofNat payload.length =
    cut - PutByte.cell state (statePtr + DeflateState.blockStart)
  payloadBytes : 0 ≤ PutByte.cell state (statePtr + DeflateState.blockStart) →
    IntermediateSpecs.DeflateSlow.intsToNats (region state
      (PutByte.cell state (statePtr + DeflateState.window) +
        PutByte.cell state (statePtr + DeflateState.blockStart))
      (cut - PutByte.cell state (statePtr + DeflateState.blockStart))) = payload
  payloadRawBytes : 0 ≤ PutByte.cell state (statePtr + DeflateState.blockStart) →
    ByteString (region state
      (PutByte.cell state (statePtr + DeflateState.window) +
        PutByte.cell state (statePtr + DeflateState.blockStart))
      (cut - PutByte.cell state (statePtr + DeflateState.blockStart)))
  bytes : ∀ byte ∈ payload, byte < 256
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The lazy lag: one consumed byte is not yet tallied while a match is
available. -/
def lag (state : Globals) (statePtr : Int) : Int :=
  if PutByte.cell state (statePtr + DeflateState.matchAvailable) ≠ 0 then 1 else 0

/-- The match `(match_start, match_length)` recorded for the window position
`strstart - back`, as a history match on the consumed input `C`.  The window
position `strstart - back` is the input position `|C| - lookahead - back`.
-/
def MatchAt (C : List Nat) (state : Globals) (statePtr back : Int) : Prop :=
  let dist := BV.binaryTotal 32 .sub
    (BV.binaryTotal 32 .sub (PutByte.cell state (statePtr + DeflateState.strstart)) back)
    (PutByte.cell state (statePtr + DeflateState.matchStart))
  let len := PutByte.cell state (statePtr + DeflateState.matchLength)
  dist ≤ 32768 ∧ 3 ≤ len ∧ len ≤ 258 ∧
    HistMatch C
      (C.length - (PutByte.cell state (statePtr + DeflateState.lookahead) + back).toNat)
      dist.toNat len.toNat
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The first-call cells left by `deflateReset`. -/
structure Fresh (state : Globals) (statePtr : Int) : Prop where
  facts : InitialCellFacts state statePtr
  pendingZero : PutByte.cell state (statePtr + DeflateState.pending) = 0
  biValidZero : BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr)) = 0

/-- The semantic half of `HeadAt` at the stream `statePtr->strm`. -/
structure SemCore (state : Globals) (statePtr : Int) : Prop where
  lookaheadNonneg : 0 ≤ PutByte.cell state (statePtr + DeflateState.lookahead)
  history : ∃ history : LazyHistory state statePtr
      (PutByte.cell state (statePtr + DeflateState.strstart) - lag state statePtr),
    Int.ofNat history.next.length +
        PutByte.cell state (statePtr + DeflateState.lookahead) + lag state statePtr =
      Int.ofNat (consumed state (DeflateSlow.TrFlushBlockCodec.stream state statePtr)).length
  live : LiveSuffix (IntermediateSpecs.Deflate.live state statePtr)
    (consumed state (DeflateSlow.TrFlushBlockCodec.stream state statePtr))
  lagLe : lag state statePtr ≤ PutByte.cell state (statePtr + DeflateState.strstart)
  pendingMatch : BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.matchLength)) = true →
    PutByte.cell state (statePtr + DeflateState.matchAvailable) ≠ 0 ∧
      MatchAt (consumed state (DeflateSlow.TrFlushBlockCodec.stream state statePtr)) state
        statePtr 1
  /-- The raw bit-buffer bounds of `CodecBitstreamLayout`. -/
  rawBits : 0 ≤ PutByte.cell state (statePtr + DeflateState.biBuf) ∧
    PutByte.cell state (statePtr + DeflateState.biBuf) < 65536 ∧
    0 ≤ PutByte.cell state (statePtr + DeflateState.biValid) ∧
    PutByte.cell state (statePtr + DeflateState.biValid) < 4294967296
  /-- The zlib header is in the logical output. -/
  headerPresent : 2 ≤ (DeflateSlow.logicalOutput state
    (DeflateSlow.TrFlushBlockCodec.stream state statePtr)).length
  /-- The bit buffer holds no bits above `bi_valid`. -/
  bitCanonical : DeflateSlow.PendingBitBufferCanonical state statePtr

def Core (state : Globals) (strm : Int) : Prop :=
  (PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) =
      DeflateState.INIT_STATE →
    Fresh state (PutByte.cell state (strm + ZStream.state))) ∧
  (PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) ≠
      DeflateState.INIT_STATE →
    SemCore state (PutByte.cell state (strm + ZStream.state)))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `Core` required only while the stream is not finishing. -/
def Guarded (Core : Globals → Int → Prop) (state : Globals) (strm : Int) : Prop :=
  PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) ≠
      DeflateState.FINISH_STATE →
    Core state strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
variable (Core : Globals → Int → Prop)

/-- The status-guarded `Core` and the wrapper fact. -/
def WrapGuarded (state : Globals) (strm : Int) : Prop :=
  Guarded Core state strm ∧ WrapperCarry state strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `compressBound` of the original input length. -/
def origBound (state : Globals) (strm : Int) : Int :=
  TCB.compressBound
    (PutByte.cell state (strm + ZStream.totalIn) + PutByte.cell state (strm + ZStream.availIn) +
      state.vars "source_len")

structure Slack (state : Globals) (strm : Int) : Prop where
  finished :
    PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.status) =
        DeflateState.FINISH_STATE →
      PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.wrap) ≤ 0 →
        4294967295 < origBound state strm
  chunk :
    PutByte.cell state (PutByte.cell state (strm + ZStream.state) + DeflateState.strm) = strm →
      0 < state.vars "left" →
        4294967295 ≤ PutByte.cell state (strm + ZStream.totalOut) +
          PutByte.cell state (strm + ZStream.availOut)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
def Carry : Globals → Int → Prop := fun state strm =>
  WrapGuarded Core state strm ∧ Slack state strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end
