-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code

/-
zlib 1.3.1 public constants.

Source: Signed status and flush values use
the unbounded integer fragment: all executions stay in the C `int` range.
Unsigned quantities use explicit fixed-width operations at their use sites.
-/

namespace LHL.Bench.Clib.Zlib.Constants

def Z_NO_FLUSH : Int := 0
def Z_FINISH : Int := 4
def Z_BLOCK : Int := 5
def Z_OK : Int := 0
def Z_STREAM_END : Int := 1
def Z_NEED_DICT : Int := 2
def Z_STREAM_ERROR : Int := -2
def Z_DATA_ERROR : Int := -3
def Z_MEM_ERROR : Int := -4
def Z_BUF_ERROR : Int := -5
def Z_VERSION_ERROR : Int := -6

def Z_UNKNOWN : Int := 2

def Z_DEFAULT_COMPRESSION : Int := -1
def Z_DEFLATED : Int := 8
def Z_FILTERED : Int := 1
def Z_HUFFMAN_ONLY : Int := 2
def Z_RLE : Int := 3
def Z_FIXED : Int := 4
def Z_DEFAULT_STRATEGY : Int := 0

end LHL.Bench.Clib.Zlib.Constants
