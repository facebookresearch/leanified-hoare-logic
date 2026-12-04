-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code

/-
Read-only tables stored at fixed logical addresses in `mem`.

`clcidx` (:269-272) of `tinf_decode_trees`, `length_bits`, `length_base`,
`dist_bits`, `dist_base` (:394-417) of `tinf_inflate_block_data`. Cell zero
remains the null pointer; the tables follow it, one cell per element. The
lists are used only to state and build the initial memory image; the
transcribed code reads the tables through ordinary `mem` loads at the
addresses below.
-/

namespace LHL.Bench.Clib.Tinf.StaticMemory

/-- `clcidx[19]` (tinflate.c:269-272), `unsigned char`. -/
def clcidx : List Int :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- `length_bits[30]` (tinflate.c:394-398), `unsigned char`. -/
def lengthBits : List Int :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3,
   4, 4, 4, 4, 5, 5, 5, 5, 0, 127]

/-- `length_base[30]` (tinflate.c:400-404), `unsigned short`. -/
def lengthBase : List Int :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59,
   67, 83, 99, 115, 131, 163, 195, 227, 258, 0]

/-- `dist_bits[30]` (tinflate.c:407-411), `unsigned char`. -/
def distBits : List Int :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8,
   9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

/-- `dist_base[30]` (tinflate.c:413-417), `unsigned short`. -/
def distBase : List Int :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769,
   1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]

def clcidxAddr : Int := 1
def lengthBitsAddr : Int := clcidxAddr + clcidx.length
def lengthBaseAddr : Int := lengthBitsAddr + lengthBits.length
def distBitsAddr : Int := lengthBaseAddr + lengthBase.length
def distBaseAddr : Int := distBitsAddr + distBits.length
def firstFree : Int := distBaseAddr + distBase.length

def image : List Int := [0] ++ clcidx ++ lengthBits ++ lengthBase ++ distBits ++ distBase

end LHL.Bench.Clib.Tinf.StaticMemory
