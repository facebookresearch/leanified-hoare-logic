-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pdclib.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# Models of the library functions

`lowerC` is `tolower` in PDCLib's "C" locale: the letters `'A'` to `'Z'`
lowered, every other byte unchanged, and `EOF` (-1) mapped to 0, the
`lower` field of the table's `EOF` entry (C requires `tolower(EOF)` to be
`EOF`; PDCLib's table says 0, and the model follows the code).

`memchrIndex cells c` is the position of the first cell equal to `c` as an
`unsigned char`.
-/

namespace LHL.Bench.Clib.Pdclib.IntermediateSpecs

open LHL LHL.Bench.Clib
/-- `tolower` in PDCLib's "C" locale, on -1 (`EOF`) to 255. -/
def lowerC (c : Int) : Int := if c = -1 then 0 else if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- The position of the first cell equal to `c` as an `unsigned char`. -/
def memchrIndex (cells : List Int) (c : Int) : Option Nat :=
  cells.findIdx? fun x => BV.norm 8 x = BV.norm 8 c

end LHL.Bench.Clib.Pdclib.IntermediateSpecs
