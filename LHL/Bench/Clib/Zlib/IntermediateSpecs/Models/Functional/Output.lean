-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Base

/-!
# Functional models: the compressor's output

`trees.c` writes the compressed stream in two places: whole bytes go to
`pending_buf` (at `pending_buf + pending`), and up to sixteen more bits wait
in the bit buffer `bi_buf`, whose `bi_valid` low bits are valid. The emitted
stream is the buffered bytes, each least significant bit first, followed by the
held bits (`bits`). The emitters' contracts say how a call extends it:

* `put_byte`, `put_short`, `putShortMSB` append bytes (`AppendsBytes`);
* `send_bits`, `send_code`, `bi_windup`, `tr_flush_bits` and the block
  emitters append bits and keep the bit buffer canonical (`Appends`).

`flush_pending` reads the pending bytes from `pending_out` instead (`queue`):
the two views agree whenever `pending_out = pending_buf`, which holds at every
emission (zlib returns to the caller before emitting while a partial flush is
outstanding).
-/

open LHL.Bench.Clib.Zlib.TCB
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Output
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
open LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
def pendingBuf (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.pendingBuf
def pendingCount (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.pending
def pendingOut (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.pendingOut
def pendingBufSize (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.pendingBufSize
def bitBuffer (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.biBuf
def bitCount (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.biValid

/-- The bytes emitted into the pending buffer since it was last emptied. -/
def buffered (state : Globals) (statePtr : Int) : List Int :=
  region state (pendingBuf state statePtr) (pendingCount state statePtr)

/-- The bits waiting in the bit buffer, in transmission order. -/
def held (state : Globals) (statePtr : Int) : List Nat :=
  lsbBits (bitBuffer state statePtr).toNat (bitCount state statePtr).toNat

/-- The emitted stream since the pending buffer was last emptied: the buffered
bytes, least significant bit first, then the held bits. -/
def bits (state : Globals) (statePtr : Int) : List Nat :=
  ZlibFormat.bitsOfBytes (bytesNat (buffered state statePtr)) ++ held state statePtr

/-- The bit buffer holds at most sixteen bits and nothing above them. -/
def Canonical (state : Globals) (statePtr : Int) : Prop :=
  0 ≤ bitCount state statePtr ∧ bitCount state statePtr ≤ 16 ∧
    0 ≤ bitBuffer state statePtr ∧
    bitBuffer state statePtr < 2 ^ (bitCount state statePtr).toNat

/-- No bit is held: the stream ends on a byte boundary. -/
def Aligned (state : Globals) (statePtr : Int) : Prop :=
  bitCount state statePtr = 0 ∧ bitBuffer state statePtr = 0

/-- The zero bits that complete the last byte of the stream. -/
def padding (state : Globals) (statePtr : Int) : Nat :=
  (8 - (bitCount state statePtr).toNat % 8) % 8

/-- The state block is valid memory, the pending buffer has room for `room`
more bytes and holds bytes, and appending them cannot reach the state block. -/
structure Room (state : Globals) (statePtr : Int) (room : Nat) : Prop where
  block : RegionValid state statePtr DeflateState.size
  countNonneg : 0 ≤ pendingCount state statePtr
  fits : RegionValid state (pendingBuf state statePtr)
    (pendingCount state statePtr + room)
  noWrap : pendingCount state statePtr + room < 18446744073709551616
  separate : Disjoint statePtr DeflateState.size (pendingBuf state statePtr)
    (pendingCount state statePtr + room)
  bytes : ByteString (buffered state statePtr)

/-- The cells an emission of at most `room` bytes may change: the next `room`
cells of the pending buffer, its count, and the bit buffer. -/
def Touched (state : Globals) (statePtr : Int) (room : Nat) (index : Nat) : Prop :=
  Span (pendingBuf state statePtr + pendingCount state statePtr) room index ∨
    At (statePtr + DeflateState.pending) index ∨
    At (statePtr + DeflateState.biBuf) index ∨
    At (statePtr + DeflateState.biValid) index

/-- `bytes` were appended to the pending buffer, nothing else changed (the bit
buffer included). -/
structure AppendsBytes (before after : Globals) (statePtr : Int) (bytes : List Int) :
    Prop where
  buffered : buffered after statePtr = buffered before statePtr ++ bytes
  count : pendingCount after statePtr = pendingCount before statePtr + bytes.length
  frame : MemOnly before after (fun index =>
    Span (pendingBuf before statePtr + pendingCount before statePtr) bytes.length index ∨
      At (statePtr + DeflateState.pending) index)

/-- `appended` was appended to the emitted stream, moving at most `room` whole
bytes into the pending buffer; the bit buffer stays canonical and the pending
buffer holds bytes; nothing else changed. -/
structure Appends (before after : Globals) (statePtr : Int) (appended : List Nat)
    (room : Nat) : Prop where
  stream : bits after statePtr = bits before statePtr ++ appended
  canonical : Canonical after statePtr
  bytes : ByteString (buffered after statePtr)
  grows : pendingCount before statePtr ≤ pendingCount after statePtr ∧
    pendingCount after statePtr ≤ pendingCount before statePtr + room
  frame : MemOnly before after (Touched before statePtr room)

/-! ## The flush view -/

/-- The bytes waiting to be copied to the caller: `pending` bytes from
`pending_out`. -/
def queue (state : Globals) (statePtr : Int) : List Int :=
  region state (pendingOut state statePtr) (pendingCount state statePtr)

/-- The queued bytes, then the held bits. -/
def queuedBits (state : Globals) (statePtr : Int) : List Nat :=
  ZlibFormat.bitsOfBytes (bytesNat (queue state statePtr)) ++ held state statePtr

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Output
