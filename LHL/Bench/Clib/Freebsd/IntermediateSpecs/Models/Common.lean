-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# Vocabulary shared by the FreeBSD models

What the contracts read out of memory beyond `../../../CLibHard/Memory.lean`:
the contents of a C string, and a truth value as C returns it.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib LHL.Bench.Clib.Hard
/-- The contents of the C string at `s`: its `char` cells as bytes
(`BV.norm 8`), up to the terminating NUL, excluded. For a string meeting
`CString state s n`, this is the `n` bytes before the NUL. -/
def cstr (state : Globals) (s : Int) : List Int :=
  (((memory state).drop s.toNat).map (BV.norm 8)).takeWhile (· ≠ 0)

/-- A truth value as a C `int`: 1 or 0. -/
def truth (b : Bool) : Int := if b then 1 else 0

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
