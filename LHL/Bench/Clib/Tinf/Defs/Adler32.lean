-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.Defs.Layout

/-
tinf's Adler-32.

Source: `A32_BASE` 65521, `A32_NMAX` 5552.
`s1`, `s2`, `length` are `unsigned int` (`BV.* 32`); the sixteen
`s1 += buf[j]; Deviations:

  * `int k` holds `length < A32_NMAX ? length : A32_NMAX`, at most 5552, so
    C's signed `k / 16` and `k % 16` are the unsigned `BV.udiv 32`/`BV.urem 32`
    of its pattern.
  * `for (i = ...; i; --i, buf += 16)`: the step `--i, buf += 16` ends the body.
-/

namespace LHL.Bench.Clib.Tinf.Adler32

open LHL LHL.Bench.Clib
def A32_BASE : Int := 65521
end LHL.Bench.Clib.Tinf.Adler32
