-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code

/-
Logical-cell layout of tinf's two structures, its result codes, the stack
objects, and the width helper the transcription shares.

Source: Declaration order is preserved; every scalar, every pointer and
every array element occupies one cell, so `unsigned short symbols[288]` is
288 cells holding 16-bit values.

Data model (LP64, as the C is built for the difftest): `unsigned char`,
`unsigned short`, `unsigned int` are 8, 16 and 32 bits wide; `int` is 32 bits,
held as its two's-complement bit pattern; `unsigned long` is 64 bits; a
pointer is an unbounded integer offset into `mem`, and a pointer difference
(`ptrdiff_t`, 64-bit) is the integer difference of two offsets.
-/

namespace LHL.Bench.Clib.Tinf

open LHL LHL.Bench.Clib
/-! ## Result codes (tinf.h:51-55)

The enumerators' integer values. A function returning `int` returns them as
plain integers (`-3`, not its 32-bit pattern), and every caller compares a
result with them for equality only, so nothing depends on the encoding. -/

def TINF_OK : Int := 0
def TINF_DATA_ERROR : Int := -3
def TINF_BUF_ERROR : Int := -5

/-! ## Width helpers -/

/-! ## `struct tinf_tree` (tinflate.c:37-41) -/

namespace Tree

def size : Int := 305

end Tree

/-! ## `struct tinf_data` (tinflate.c:43-56) -/

namespace Data

/-- `struct tinf_tree ltree`. -/
def ltree : Int := 8
/-- `struct tinf_tree dtree`. -/
def dtree : Int := ltree + Tree.size
def size : Int := dtree + Tree.size

end Data

/-! ## Stack objects

The address-taken locals, allocated from the arena on entry and released on
return: `struct tinf_data d` of `tinf_uncompress`, `unsigned char
lengths[288 + 32]` of `tinf_decode_trees`, `unsigned short offs[16]` of
`tinf_build_tree`. They nest at most in that order, so the stack never holds
more than their sum. -/

def lengthsCells : Int := 288 + 32
def offsCells : Int := 16
def stackCells : Int := Data.size + lengthsCells + offsCells

end LHL.Bench.Clib.Tinf
