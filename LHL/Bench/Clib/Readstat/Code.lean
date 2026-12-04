/-
  SPDX-License-Identifier: MIT

  ReadStat CKHashTable (pyreadstat 1.3.7).

  The transcribed C functions as LHL procedures.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  No driver: each function is a task of its own.  Memory is the array
  `mem` of `mem_cap` cells; a pointer is a cell offset, one cell per C
  object of the element type (`uint8_t`, `uint32_t`, a structure field),
  cell zero is null, and C widths are explicit bit-vector operations.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Clib.Readstat

def ck_hash_insert_nocopyBody : Cmd :=
  WHEN (BV.eq 64 (A "mem" (V "table")) 0) (RETURN 0) ;;
  "hash_key" ::= BV.urem 64 (V "hash_key") (A "mem" (V "table")) ;;
  "end" ::= BV.urem 64 (BV.sub 64 (BV.add 64 (V "hash_key") (A "mem" (V "table"))) 1) (A "mem" (V "table")) ;;
  WHILE (!? (BV.eq 64 (V "hash_key") (V "end"))) (
    "entry" ::= A "mem" (V "table" + 2) + 3 * V "hash_key" ;;
    IF (BV.eq 64 (A "mem" (A "mem" (V "table" + 2) + 3 * V "hash_key" + 1)) 0) (
      "mem"⟦V "table" + 1⟧ ::= BV.add 64 (A "mem" (V "table" + 1)) 1 ;;
      "mem"⟦V "entry"⟧ ::= V "key_offset" ;;
      "mem"⟦V "entry" + 1⟧ ::= V "keylen" ;;
      "mem"⟦V "entry" + 2⟧ ::= V "value" ;;
      RETURN 1) (
      WHEN (BV.eq 64 (A "mem" (V "entry" + 1)) (V "keylen") &&? BV.eq 64 (A "mem" (V "entry")) (V "key_offset")) (
        "mem"⟦V "entry" + 2⟧ ::= V "value" ;;
        RETURN 1)) ;;
    "hash_key" ::= BV.add 64 (V "hash_key") 1 ;;
    "hash_key" ::= BV.urem 64 (V "hash_key") (A "mem" (V "table"))) ;;
  RETURN 0

/-- CKHashTable.c:182-207. Store `value` under the key `(key_offset, keylen)` in the first slot of the linear probe from `hash_key` that is empty or holds the key; 1, or 0 when the probe finds none. -/
def ck_hash_insert_nocopy : Proc :=
  proc ["key_offset", "keylen", "hash_key", "value", "table"] ["end", "entry"] ck_hash_insert_nocopyBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("ck_hash_insert_nocopy", ck_hash_insert_nocopy)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Readstat
