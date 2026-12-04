-- SPDX-License-Identifier: Apache-2.0
/-
  clib benchmark `heatshrinkMain`: program and specification.

  Generated benchmark driver (do not edit).  The heatshrink driver
  `roundTripProgram` against the library's claim `TCB.roundTrip`
  (`LHL/Bench/Clib/Heatshrink/TCB.lean`); the task is `Holds spec program`.
  `LHL/Bench/Clib/Heatshrink/Table.lean` lists contracts of the library's
  procedures. Well-formedness: `LHL/Bench/Clib/Heatshrink/Wf.lean`.
-/
import LHL.Bench.Clib.Heatshrink.Table

namespace LHL.Bench.ClibMain.HeatshrinkMain

def spec : Spec := LHL.Bench.Clib.Heatshrink.TCB.roundTrip.toSpec

def program : Program := LHL.Bench.Clib.Heatshrink.roundTripProgram

end LHL.Bench.ClibMain.HeatshrinkMain
