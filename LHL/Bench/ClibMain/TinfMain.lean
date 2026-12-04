-- SPDX-License-Identifier: Apache-2.0
/-
  clib benchmark `tinfMain`: program and specification.

  Generated benchmark driver (do not edit).  The tinf driver
  `zlibUncompressProgram` against the library's claim `TCB.zlibUncompress`
  (`LHL/Bench/Clib/Tinf/TCB.lean`); the task is `Holds spec program`.
  `LHL/Bench/Clib/Tinf/Table.lean` lists contracts of the library's
  procedures. Well-formedness: `LHL/Bench/Clib/Tinf/Wf.lean`.
-/
import LHL.Bench.Clib.Tinf.Table

namespace LHL.Bench.ClibMain.TinfMain

def spec : Spec := LHL.Bench.Clib.Tinf.TCB.zlibUncompress.toSpec

def program : Program := LHL.Bench.Clib.Tinf.zlibUncompressProgram

end LHL.Bench.ClibMain.TinfMain
