-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code

/-! Merged module (notes3/merge3.py) of: DeflateState, ZStream, InflateState. -/

section -- DeflateState
/-
Logical-cell layout of `deflate_state`.

Source: Declaration order and inline-array
lengths are preserved. A `ct_data` occupies two logical cells and a
`tree_desc` three; pointers and scalar C objects otherwise occupy one cell.
-/

namespace LHL.Bench.Clib.Zlib.DeflateState

open LHL LHL.Bench.Clib
def INIT_STATE : Int := 42
def BUSY_STATE : Int := 113
def FINISH_STATE : Int := 666

def needMore : Int := 0
def blockDone : Int := 1
def finishStarted : Int := 2
def finishDone : Int := 3

def strm : Int := 0
def status : Int := 1
def pendingBuf : Int := 2
def pendingBufSize : Int := 3
def pendingOut : Int := 4
def pending : Int := 5
def wrap : Int := 6
def gzhead : Int := 7
def method : Int := 9
def lastFlush : Int := 10
def wSize : Int := 11
def wBits : Int := 12
def wMask : Int := 13
def window : Int := 14
def windowSize : Int := 15
def prev : Int := 16
def head : Int := 17
def insH : Int := 18
def hashSize : Int := 19
def hashBits : Int := 20
def hashMask : Int := 21
def hashShift : Int := 22
def blockStart : Int := 23
def matchLength : Int := 24
def prevMatch : Int := 25
def matchAvailable : Int := 26
def strstart : Int := 27
def matchStart : Int := 28
def lookahead : Int := 29
def prevLength : Int := 30
def maxChainLength : Int := 31
def maxLazyMatch : Int := 32
def level : Int := 33
def strategy : Int := 34
def goodMatch : Int := 35
def niceMatch : Int := 36

def ctDataCells : Int := 2
def heapSize : Int := 573
def dynLtree : Int := 37
def dynLtreeCells : Int := heapSize * ctDataCells
def dynDtree : Int := dynLtree + dynLtreeCells
def dynDtreeCells : Int := 61 * ctDataCells
def blTree : Int := dynDtree + dynDtreeCells
def blTreeCells : Int := 39 * ctDataCells
def lDesc : Int := blTree + blTreeCells
def dDesc : Int := lDesc + 3
def blDesc : Int := dDesc + 3
def blCount : Int := blDesc + 3
def blCountCells : Int := 16
def heap : Int := blCount + blCountCells
def heapCells : Int := heapSize
def heapLen : Int := heap + heapCells
def heapMax : Int := heapLen + 1
def depth : Int := heapMax + 1
def depthCells : Int := heapSize
def symBuf : Int := depth + depthCells
def litBufsize : Int := symBuf + 1
def symNext : Int := litBufsize + 1
def symEnd : Int := symNext + 1
def optLen : Int := symEnd + 1
def staticLen : Int := optLen + 1
def matchesField : Int := staticLen + 1
def insert : Int := matchesField + 1
def biBuf : Int := insert + 1
def biValid : Int := biBuf + 1
def highWater : Int := biValid + 1
def size : Int := highWater + 1

end LHL.Bench.Clib.Zlib.DeflateState
end -- DeflateState

section -- ZStream
/-
Logical-cell layout of `z_stream`.

Source: The field order is identical to the C
declaration. One C scalar or pointer occupies one logical memory cell; this is
the benchmark's documented memory abstraction, not a byte-level ABI model.

Data model: `uInt` is 32-bit, `uLong` is 64-bit (LP64), and pointers are
unbounded non-negative offsets into `mem`. C signed `int` fields use unbounded
integers because their zlib values remain in range.
-/

namespace LHL.Bench.Clib.Zlib.ZStream

open LHL LHL.Bench.Clib
def nextIn : Int := 0
def availIn : Int := 1
def totalIn : Int := 2
def nextOut : Int := 3
def availOut : Int := 4
def totalOut : Int := 5
def msg : Int := 6
def state : Int := 7
def zalloc : Int := 8
def zfree : Int := 9
def opaqueField : Int := 10
def dataType : Int := 11
def adler : Int := 12
def size : Int := 14

end LHL.Bench.Clib.Zlib.ZStream
end -- ZStream

section -- InflateState
/-
Logical-cell layout of `struct inflate_state` and `code`.

Sources:
The declaration order is preserved. Scalar and pointer fields occupy one cell.
Each `code` occupies three cells (`op`, `bits`, `val`) rather than reproducing
the C byte ABI. Inline array lengths are unchanged.
-/

namespace LHL.Bench.Clib.Zlib.InflateState

open LHL LHL.Bench.Clib
/- `inflate_mode`, source `inflate.h:20-54`. C assigns consecutive values. -/
def HEAD : Int := 16180
def FLAGS : Int := 16181
def TIME : Int := 16182
def OS : Int := 16183
def EXLEN : Int := 16184
def EXTRA : Int := 16185
def NAME : Int := 16186
def COMMENT : Int := 16187
def HCRC : Int := 16188
def DICTID : Int := 16189
def DICT : Int := 16190
def TYPE : Int := 16191
def TYPEDO : Int := 16192
def STORED : Int := 16193
def COPY_ : Int := 16194
def COPY : Int := 16195
def TABLE : Int := 16196
def LENLENS : Int := 16197
def CODELENS : Int := 16198
def LEN_ : Int := 16199
def LEN : Int := 16200
def LENEXT : Int := 16201
def DIST : Int := 16202
def DISTEXT : Int := 16203
def MATCH : Int := 16204
def LIT : Int := 16205
def CHECK : Int := 16206
def LENGTH : Int := 16207
def DONE : Int := 16208
def BAD : Int := 16209
def MEM : Int := 16210
def SYNC : Int := 16211

def strm : Int := 0
def mode : Int := 1
def last : Int := 2
def wrap : Int := 3
def havedict : Int := 4
def flags : Int := 5
def dmax : Int := 6
def check : Int := 7
def total : Int := 8
def head : Int := 9
def wbits : Int := 10
def wsize : Int := 11
def whave : Int := 12
def wnext : Int := 13
def window : Int := 14
def hold : Int := 15
def bits : Int := 16
def length : Int := 17
def offset : Int := 18
def extra : Int := 19
def lencode : Int := 20
def distcode : Int := 21
def lenbits : Int := 22
def distbits : Int := 23
def ncode : Int := 24
def nlen : Int := 25
def ndist : Int := 26
def haveField : Int := 27
def next : Int := 28

def lensBase : Int := 29
def lensCount : Int := 320
def workBase : Int := lensBase + lensCount
def workCount : Int := 288
def codesBase : Int := workBase + workCount
def enoughLens : Int := 852
def enoughDists : Int := 592
def enough : Int := enoughLens + enoughDists
def codeCells : Int := 3
def codesCells : Int := enough * codeCells

def sane : Int := codesBase + codesCells
def back : Int := sane + 1
def was : Int := back + 1
def size : Int := was + 1

end LHL.Bench.Clib.Zlib.InflateState
end -- InflateState
