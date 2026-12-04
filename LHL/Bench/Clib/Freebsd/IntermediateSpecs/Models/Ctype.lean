-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# The ASCII character classes

Any other `int` is in none of them.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

/-- White space: space, `\t`, `\n`, `\v`, `\f`, `\r`. -/
def isSpace (c : Int) : Bool := c = 32 || (9 ≤ c && c ≤ 13)

/-- A seven-bit code. -/
def isAscii (c : Int) : Bool := 0 ≤ c && c < 128

/-- `A` to `Z`. -/
def isUpper (c : Int) : Bool := 65 ≤ c && c ≤ 90

/-- `a` to `z`. -/
def isLower (c : Int) : Bool := 97 ≤ c && c ≤ 122

/-- A letter. -/
def isAlpha (c : Int) : Bool := isUpper c || isLower c

/-- `0` to `9`. -/
def isDigit (c : Int) : Bool := 48 ≤ c && c ≤ 57

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
