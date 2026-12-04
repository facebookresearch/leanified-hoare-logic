-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Defs.InflateState
import LHL.Bench.Clib.Zlib.Defs.StaticMemory

/-! Merged module (notes3/merge3.py) of: InflateTable, FixedTables. -/

section -- InflateTable
/-
Canonical inflate decoding-table construction.

Source: Pointers address the shared
logical-cell memory. The C local arrays `count[16]` and `offs[16]` are obtained
from the manual arena. A `code` table entry occupies three logical cells as
specified by `InflateState.lean`.
-/

namespace LHL.Bench.Clib.Zlib.InflateTable

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.InflateState LHL.Bench.Clib.Zlib.StaticMemory
def CODES : Int := 0
def LENS : Int := 1
def DISTS : Int := 2
def maxBits : Int := 15

end LHL.Bench.Clib.Zlib.InflateTable
end -- InflateTable

section -- FixedTables
/-
Runtime construction of DEFLATE's fixed decode tables.

The benchmark rebuilds the tables after
each top-level arena reset instead of caching process-global pointers, whose
lifetime would cross arena resets. The generated entries are otherwise those
of zlib's `inffixed.h`.
-/

namespace LHL.Bench.Clib.Zlib.FixedTables

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.FixedTables
end -- FixedTables
