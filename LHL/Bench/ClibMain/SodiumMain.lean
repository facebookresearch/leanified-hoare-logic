-- SPDX-License-Identifier: Apache-2.0
/-
  clib benchmark `sodiumMain`: program and specification.

  Generated benchmark driver (do not edit).  The sodium driver
  `roundTripProgram` against the library's claim `TCB.roundTrip`
  (`LHL/Bench/Clib/Sodium/TCB.lean`); the task is `Holds spec program`.
  `LHL/Bench/Clib/Sodium/Table.lean` lists contracts of the library's
  procedures. Well-formedness: `LHL/Bench/Clib/Sodium/Wf.lean`.
-/
import LHL.Bench.Clib.Sodium.Table

namespace LHL.Bench.ClibMain.SodiumMain

def spec : Spec := LHL.Bench.Clib.Sodium.TCB.roundTrip.toSpec

def program : Program := LHL.Bench.Clib.Sodium.roundTripProgram

end LHL.Bench.ClibMain.SodiumMain
