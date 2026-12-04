-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Defs.InflateState
import LHL.Bench.Clib.Zlib.Defs.Constants

/-! Merged module (notes3/merge3.py) of: InflateWindow, InflateInit. -/

section -- InflateWindow
/-
Sliding-window update for inflate.

Source: This is a direct transcription;
the only representation change is that allocation returns an offset into
`mem`, and all pointer arithmetic is arithmetic on that offset.
-/

namespace LHL.Bench.Clib.Zlib.InflateWindow

open LHL LHL.Bench.Clib
/- Their
composition below is definitionally the original updatewindow body. -/

end LHL.Bench.Clib.Zlib.InflateWindow
end -- InflateWindow

section -- InflateInit
/-
Initialization and reset functions for inflate.

Source: Function boundaries, validation
order, state writes, and return codes follow the C. Function-pointer fields use
`1` as the installed arena allocator/free marker; freeing is the documented
top-level arena reset. `sizeof(z_stream)` is its 14-cell logical layout size.
-/

namespace LHL.Bench.Clib.Zlib.InflateInit

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
def defaultWindowBits : Int := 15

end LHL.Bench.Clib.Zlib.InflateInit
end -- InflateInit
