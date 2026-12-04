-- SPDX-License-Identifier: Apache-2.0
/-
  clib benchmark `lmdbMain`: program and specification.

  Generated benchmark driver (do not edit).  The lmdb driver
  `idListsProgram 16` against the library's claim `TCB.idLists`
  (`LHL/Bench/Clib/Lmdb/TCB.lean`); the task is `Holds spec program`.
  The driver is instantiated at `logn = 16` (LMDB's default `MDB_IDL_LOGN`).
  `LHL/Bench/Clib/Lmdb/Table.lean` lists contracts of the library's
  procedures. Well-formedness: `LHL/Bench/Clib/Lmdb/Wf.lean`.
-/
import LHL.Bench.Clib.Lmdb.Table

namespace LHL.Bench.ClibMain.LmdbMain

def spec : Spec := (LHL.Bench.Clib.Lmdb.TCB.idLists 16).toSpec

def program : Program := (LHL.Bench.Clib.Lmdb.idListsProgram 16)

end LHL.Bench.ClibMain.LmdbMain
