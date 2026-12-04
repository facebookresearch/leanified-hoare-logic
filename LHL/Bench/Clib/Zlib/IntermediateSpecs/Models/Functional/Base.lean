-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# Functional models: memory, frames and C integers

The vocabulary shared by the functional contracts (`spec`) of the functions
whose transcription-level contracts are now `exactSpec`. A functional contract says what a
function computes in terms of a model (the emitted bit stream, the window, the
token buffer, the stream state) and which memory it may change; it does not
list the stores the body performs.

* `MemOnly before after touched`: the call changed nothing but the memory
  cells `touched` admits (scalars, other arrays and the memory size are kept).
* `Span`, `At`: the usual footprints.
* `lowByte`, `le16`, `be16`, `lsbBits`: C byte and bit conventions.
-/

open LHL.Bench.Clib.Zlib.TCB
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The value of the memory cell at `address` (`0` outside memory). -/
abbrev cell (state : Globals) (address : Int) : Int := PutByte.cell state address

/-- The field at `offset` of the structure at `base`. -/
abbrev field (state : Globals) (base offset : Int) : Int := cell state (base + offset)

/-- `after` is `before` with only memory cells admitted by `touched` changed:
the same scalars, the same other arrays, a memory of the same size. -/
def MemOnly (before after : Globals) (touched : Nat → Prop) : Prop :=
  ∃ cells : List Int, after = before.putArr "mem" cells ∧
    cells.length = (memory before).length ∧
    ∀ index, ¬ touched index → cells.getD index 0 = (memory before).getD index 0

/-- The cell indices `base, ..., base + length - 1`. -/
def Span (base length : Int) (index : Nat) : Prop :=
  base.toNat ≤ index ∧ index < base.toNat + length.toNat

/-- The one cell at `address`. -/
def At (address : Int) (index : Nat) : Prop := index = address.toNat

/-- The low eight bits of `value`: the byte a C `uch` store keeps. -/
def lowByte (value : Int) : Int := value % 256

/-- The 16-bit value `value mod 2^16` as two bytes, least significant first
(`put_short`). -/
def le16 (value : Int) : List Int := [value % 256, value % 65536 / 256]

/-- Bits 8 to 15, then bits 0 to 7, of the 32-bit value `value mod 2^32`: the
two bytes `putShortMSB` writes, most significant first. -/
def be16 (value : Int) : List Int := [value % 4294967296 / 256 % 256, value % 256]

/-- The low `width` bits of `value`, least significant first: the order in which
deflate transmits a number (RFC 1951, 3.1.1). -/
def lsbBits : Nat → Nat → List Nat
  | _, 0 => []
  | value, width + 1 => value % 2 :: lsbBits (value / 2) width

/-- The low `width` bits of `value`, most significant first: the order in which
deflate transmits a Huffman code (RFC 1951, 3.1.1). -/
def msbBits (value width : Nat) : List Nat := (lsbBits value width).reverse

/-- Cells read as bytes. -/
def bytesNat (values : List Int) : List Nat := values.map Int.toNat

/-- A C `uInt` value. -/
def UInt32 (value : Int) : Prop := 0 ≤ value ∧ value < 4294967296

/-- The arena mark: the first cell no live allocation owns. -/
def arenaMark (state : Globals) : Int := state.vars "heap_top"

/-- The sixteen scratch cells above the arena mark that `gen_codes` borrows
for `next_code` and gives back (`build_tree`, hence `build_bl_tree` and
`tr_flush_block`, may change them). -/
def ArenaScratch (state : Globals) (index : Nat) : Prop :=
  Span (arenaMark state) 16 index

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional

/-! ## The `z_stream` fields -/

namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.ZS
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def nextIn (state : Globals) (strm : Int) : Int := field state strm ZStream.nextIn
def availIn (state : Globals) (strm : Int) : Int := field state strm ZStream.availIn
def totalIn (state : Globals) (strm : Int) : Int := field state strm ZStream.totalIn
def nextOut (state : Globals) (strm : Int) : Int := field state strm ZStream.nextOut
def availOut (state : Globals) (strm : Int) : Int := field state strm ZStream.availOut
def totalOut (state : Globals) (strm : Int) : Int := field state strm ZStream.totalOut
def adler (state : Globals) (strm : Int) : Int := field state strm ZStream.adler
def statePtr (state : Globals) (strm : Int) : Int := field state strm ZStream.state

/-- The `avail_in` bytes at `next_in`: the input not yet consumed. -/
def input (state : Globals) (strm : Int) : List Int :=
  region state (nextIn state strm) (availIn state strm)

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.ZS

namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Like `MemOnly`, but the arena mark may move up (an allocation): every other
scalar, every other array, the memory size and the cells outside `touched`
are kept. -/
def ArenaOnly (before after : Globals) (touched : Nat → Prop) : Prop :=
  ∃ cells : List Int,
    after = (before.putArr "mem" cells).setVar "heap_top" (arenaMark after) ∧
    arenaMark before ≤ arenaMark after ∧
    cells.length = (memory before).length ∧
    ∀ index, ¬ touched index → cells.getD index 0 = (memory before).getD index 0

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
