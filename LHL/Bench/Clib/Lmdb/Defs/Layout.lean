-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lmdb.Code

/-
LMDB's ID lists: configuration, constants, the cell layout of `MDB_IDL` and
`MDB_ID2L`, and the `int` conventions shared by `Midl.lean` and `Mid2l.lean`.

Source: An `MDB_ID` is a `size_t` (shim/lmdb.h: `typedef size_t mdb_size_t`), so one
cell holding a 64-bit pattern. An `MDB_IDL` points at the count cell `ids[0]`;
the IDs are `ids[1..ids[0]]`, in decreasing order (midl.h:48-53), and a list
from `mdb_midl_alloc` has its capacity in `ids[-1]` (`MDB_IDL_ALLOCLEN`). An
`MDB_ID2` is two cells, `mid` then `mptr`; an `MDB_ID2L` is an array of them
whose element 0 holds the count in its `mid`, sorted by increasing `mid`.

Configuration: `MDB_IDL_LOGN` is a parameter `logn` of the transcription
(midl.h:59-61 lets a build override the default 16). `MDB_IDL_UM_MAX` is then
`(1 << (logn + 1)) - 1`, an `int` constant, below `2^31` for `logn ≤ 29`.
liblmdb is built with 16; `lmdb/difftest.py` also runs 3 (memsafe's setting),
where the capacity paths are reachable on small inputs.

`int` values. A variable of C type `int` holds its value, in
`[-2^31, 2^31)`. A wrapping `int` operation is the value of the 32-bit
two's-complement result (`sint`, `iadd`, `isub`); a conversion to `int` is
`sint`; a conversion from `int` to `size_t` is `BV.cast 64` (sign extension,
since `BV.cast 64` reduces a negative value modulo `2^64`); signed comparisons
are `BV.slt 32`/`BV.sle 32`. `unsigned` and `size_t` variables hold their
32-bit and 64-bit patterns, from `BV` operations.
-/

namespace LHL.Bench.Clib.Lmdb

open LHL LHL.Bench.Clib
/-! ## Configuration (midl.h:59-66) -/

/-! ## Constants -/

/-- `sizeof(int) * CHAR_BIT * 2` (midl.c:224): the cells of `istack`. -/
def ISTACK_CELLS : Int := 64

/-- `mdb_mid2l_insert`'s and `mdb_mid2l_append`'s results (midl.c:316-356,
midl.h:169-181). -/
def MID2L_OK : Int := 0
def MID2L_DUPLICATE : Int := -1
def MID2L_TOO_BIG : Int := -2

/-! ## `MDB_ID2` (midl.h:149-152): two cells -/

namespace Id2

end Id2

/-! ## `int` arithmetic -/

end LHL.Bench.Clib.Lmdb
