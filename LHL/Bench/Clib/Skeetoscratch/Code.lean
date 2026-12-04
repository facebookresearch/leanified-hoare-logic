/-
  SPDX-License-Identifier: Unlicense

  skeeto/scratch.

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

namespace LHL.Bench.Clib.Skeetoscratch

def urldecodeBody : Cmd :=
  "out" ::= BV.lit 32 0 ;;
  "state" ::= BV.lit 32 0 ;;
  "accum" ::= BV.lit 32 0 ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") (V "len")) (
    "c" ::= A "mem" (V "buf" + V "i") ;;
    "v" ::= BV.sub 32 (A "values" (BV.band 32 (V "c") 255)) 1 ;;
    IF (BV.eq 32 (V "state") 0) (
      IF (BV.eq 32 (V "c") 37) ("state" ::= 1) ("state" ::= 0)) (
      IF (BV.eq 32 (V "state") 1) (
        IF (BV.eq 32 (V "v") (BV.lit 32 (-1))) (
          IF (BV.eq 32 (V "c") 37) ("state" ::= 1) ("state" ::= 0)) (
          "state" ::= BV.lit 32 2 ;;
          "accum" ::= BV.shl 32 (V "v") 4)) (
        WHEN (BV.eq 32 (V "state") 2) (
          IF (BV.eq 32 (V "v") (BV.lit 32 (-1))) (
            IF (BV.eq 32 (V "c") 37) ("state" ::= 1) ("state" ::= 0)) (
            "state" ::= BV.lit 32 0 ;;
            "out" ::= BV.sub 32 (V "out") 2 ;;
            "c" ::= BV.cast 8 (BV.bor 32 (V "accum") (V "v")))))) ;;
    "mem"⟦V "buf" + V "out"⟧ ::= BV.cast 8 (V "c") ;;
    "out" ::= BV.add 32 (V "out") 1 ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  RETURN (V "out")

/-- urldecode.c:5-40. Decode the `len` bytes at `buf` in place; the decoded length. -/
def urldecode : Proc :=
  proc ["buf", "len"] ["out", "state", "accum", "i", "c", "v"] urldecodeBody

def rfc1035encodeBody : Cmd :=
  "c" ::= BV.lit 32 (-1) ;;
  "mem"⟦V "dst"⟧ ::= BV.cast 8 0 ;;
  "dst" ::= V "dst" + 1 ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") (V "len")) (
    "copy" ::= A "mem" (V "src" + V "i") ;;
    IF (BV.eq 32 (V "copy") 46) ("keep" ::= 0) ("keep" ::= 1) ;;
    IF (BV.eq 32 (V "keep") 0) ("nk" ::= 1) ("nk" ::= 0) ;;
    "mem"⟦V "dst" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (V "copy") (BV.band 32 (BV.neg 32 (V "nk")) 46)) ;;
    "mem"⟦V "dst" + ((V "c" + 2147483648) % 4294967296 - 2147483648)⟧ ::= BV.cast 8 (BV.add 32 (A "mem" (V "dst" + ((V "c" + 2147483648) % 4294967296 - 2147483648))) (V "keep")) ;;
    "c" ::= BV.band 32 (V "c") (BV.neg 32 (V "keep")) ;;
    "c" ::= BV.bor 32 (V "c") (BV.band 32 (BV.neg 32 (V "nk")) (V "i")) ;;
    "i" ::= BV.add 32 (V "i") 1)

/-- rfc1035encode.c:7-19. The `len` bytes at `src` as length-prefixed labels, `len + 1` bytes at `dst`. -/
def rfc1035encode : Proc :=
  proc ["dst", "src", "len"] ["c", "i", "copy", "keep", "nk"] rfc1035encodeBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("urldecode", urldecode),
  ("rfc1035encode", rfc1035encode)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap"), ("values", 256)]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Skeetoscratch
