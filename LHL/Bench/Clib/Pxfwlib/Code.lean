/-
  SPDX-License-Identifier: MIT

  piconomix px-fwlib 0.10.0.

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

namespace LHL.Bench.Clib.Pxfwlib

def px_ring_buf_idx_nextBody : Cmd :=
  "idx" ::= BV.add 16 (V "idx") 1 ;;
  WHEN (BV.ule 32 (A "mem" (V "px_ring_buf" + 1)) (V "idx")) ("idx" ::= 0) ;;
  RETURN (V "idx")

/-- px_ring_buf.c:37-46. The index after `idx`, wrapping to 0 at `buf_size`. -/
def px_ring_buf_idx_next : Proc :=
  proc ["px_ring_buf", "idx"] [] px_ring_buf_idx_nextBody

def px_ring_buf_wrBody : Cmd :=
  "idx_wr" ::= A "mem" (V "px_ring_buf" + 2) ;;
  "bytes_written" ::= BV.lit 16 0 ;;
  "data_u8" ::= V "data" ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0 &&? !? (BV.eq 64 (V "nr_of_bytes") 0)) (
    "next" ::= CALL "px_ring_buf_idx_next" [V "px_ring_buf", V "idx_wr"] ;;
    IF (BV.eq 32 (V "next") (A "mem" (V "px_ring_buf" + 3))) (
      "go" ::= 0) (
      "mem"⟦A "mem" (V "px_ring_buf") + V "idx_wr"⟧ ::= A "mem" (V "data_u8") ;;
      "data_u8" ::= V "data_u8" + 1 ;;
      "idx_wr" ::= CALL "px_ring_buf_idx_next" [V "px_ring_buf", V "idx_wr"] ;;
      "bytes_written" ::= BV.add 16 (V "bytes_written") 1 ;;
      "nr_of_bytes" ::= BV.sub 64 (V "nr_of_bytes") 1)) ;;
  "mem"⟦V "px_ring_buf" + 2⟧ ::= V "idx_wr" ;;
  RETURN (V "bytes_written")

/-- px_ring_buf.c:149-178. Append up to `nr_of_bytes` bytes from `data` while the buffer is not full; the number appended. -/
def px_ring_buf_wr : Proc :=
  proc ["px_ring_buf", "data", "nr_of_bytes"] ["idx_wr", "bytes_written", "data_u8", "next", "go"] px_ring_buf_wrBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("px_ring_buf_idx_next", px_ring_buf_idx_next),
  ("px_ring_buf_wr", px_ring_buf_wr)]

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

end LHL.Bench.Clib.Pxfwlib
