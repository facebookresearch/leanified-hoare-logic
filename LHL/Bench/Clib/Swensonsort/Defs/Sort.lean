-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Swensonsort.Code

/-
swenson/sort's Shell sort and binary insertion sort.

Source: One `Func` per C function, the same branches and constants,
with the conventions of the other C libraries (`../LHL/Bench/Clib/Memory.lean`): a
pointer is an integer cell offset into `mem`, one cell per `SORT_TYPE`
element, which holds the element's value. `size_t` arithmetic and
comparisons are `BV.* 64` (unsigned), the element comparisons the signed
`BV.slt 64`/`BV.sle 64`.

Deviations:

  * `sort.h` is a macro template: it is instantiated with `SORT_TYPE`
    `int64_t` and the default `SORT_CMP(x, y)` (`x < y ? -1 : (y < x ? 1 :
    0)`), and the functions are named without the `SORT_NAME` prefix
    (`shell_sort`, not `int64_shell_sort`). Each `SORT_CMP(a, b)` compared
    with 0 is the comparison it decides: `SORT_CMP(a, b) > 0` is `b < a`,
    `SORT_CMP(a, b) < 0` is `a < b`, `SORT_CMP(a, b) <= 0` is `a <= b`; the
    local `val` of `BINARY_INSERTION_FIND` holds no more than that.
  * The `static const uint64_t shell_gaps[48]` table (sort.h:64) is the
    read-only global array `shell_gaps`, whose contents are `shellGaps`
    below; a caller's state holds it (the contracts say so). `int inci`
    indexes it, `--inci` is `BV.sub 32`.
  * `while (1) { ... if (inc == 1) break; ... }` in `SHELL_SORT` and the
    `for (...; j >= location; j--) { ...; if (j == 0) break; The statements after the `break` run in the other branch.
    `while (1)` of `BINARY_INSERTION_FIND`, left by `return` only, is `WHILE
    tt`.
  * `continue` in `BINARY_INSERTION_SORT_START` is the rest of the body
    under the negated test.
  * The `static __inline`/`SORT_DEF` qualifiers are dropped.
-/

namespace LHL.Bench.Clib.Swensonsort.Sort

open LHL LHL.Bench.Clib
/-- `shell_gaps[48]` (sort.h:64), OEIS A102549 extended. -/
def shellGaps : List Int :=
  [1, 4, 10, 23, 57, 132, 301, 701, 1750, 4376, 10941, 27353, 68383, 170958, 427396,
   1068491, 2671228, 6678071, 16695178, 41737946, 104344866, 260862166, 652155416,
   1630388541, 4075971353, 10189928383, 25474820958, 63687052396, 159217630991,
   398044077478, 995110193696, 2487775484241, 6219438710603, 15548596776508,
   38871491941271, 97178729853178, 242946824632946, 607367061582366, 1518417653955916,
   3796044134889791, 9490110337224478, 23725275843061196, 59313189607652991,
   148282974019132478, 370707435047831196, 926768587619577991, 2316921469048944978,
   5792303672622362446]

end LHL.Bench.Clib.Swensonsort.Sort
