-- SPDX-License-Identifier: Apache-2.0
/-
  clib benchmark `lwipMain6`: program and specification.

  Generated benchmark driver (do not edit).  The lwip driver
  `ip6Program` against the library's claim `TCB.ip6RoundTrip`
  (`LHL/Bench/Clib/Lwip/TCB.lean`); the task is `Holds spec program`.
  `LHL/Bench/Clib/Lwip/Table.lean` lists contracts of the library's
  procedures. Well-formedness: `LHL/Bench/Clib/Lwip/Wf.lean`.
-/
import LHL.Bench.Clib.Lwip.Table

namespace LHL.Bench.ClibMain.LwipMain6

def spec : Spec := LHL.Bench.Clib.Lwip.TCB.ip6RoundTrip.toSpec

def program : Program := LHL.Bench.Clib.Lwip.ip6Program

end LHL.Bench.ClibMain.LwipMain6
