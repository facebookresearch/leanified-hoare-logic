/-
  SPDX-License-Identifier: Apache-2.0

  The C library procedures shared by the clib libraries: one array `mem`
  of cells, an arena (`mem_cap`, `heap_top`) and the libc functions the
  transcriptions call.

  A pointer is an integer offset into `mem`, a structure is a block of
  cells with constant field offsets, and C values keep their widths
  through explicit bit-vector operations.  Cell zero is the null pointer.

  The arena serves two uses.  A stack object (an address-taken local) is
  allocated and released on return by restoring `heap_top`, which is how
  a stack behaves; the arena's capacity stands for the stack's.  A heap
  block is allocated by `malloc` and never reused: `free` releases
  nothing, which only a long-running program could observe.  An exhausted
  arena is reported as C reports it (`-1` from `arena_alloc`, null from
  `malloc`).  `memset`, `memcpy` and `memmove` are the C library's, byte
  by byte; `memmove` copies forwards when the destination lies below the
  source and backwards otherwise.

  Generated benchmark module (do not edit).  Imports only `LHL.Core` and `LHL.Notation`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Clib.Memory

def arena_resetBody : Cmd :=
  WHEN (V "first_free" <? 1 ||? G "mem_cap" <? V "first_free") FAIL ;;
  G "heap_top" ::= V "first_free"

/-- Reset the arena at the start of a top-level operation. -/
def arena_reset : Proc :=
  proc ["first_free"] [] arena_resetBody

def arena_allocBody : Cmd :=
  WHEN (V "cells" <? 0) (RETURN (-1)) ;;
  "base" ::= G "heap_top" ;;
  "next" ::= V "base" + V "cells" ;;
  WHEN (G "mem_cap" <? V "next") (RETURN (-1)) ;;
  G "heap_top" ::= V "next" ;;
  RETURN (V "base")

/-- Allocate `cells` consecutive cells; `-1` on a negative request or when the arena is exhausted, `heap_top` then unchanged. -/
def arena_alloc : Proc :=
  proc ["cells"] ["base", "next"] arena_allocBody

def memsetBody : Cmd :=
  "i" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "i") (V "n")) (
    "mem"⟦V "s" + V "i"⟧ ::= BV.cast 8 (V "c") ;;
    "i" ::= BV.add 64 (V "i") 1)

/-- `void *memset(void *s, int c, size_t n)`: every byte of `[s, s+n)` set to `(unsigned char)c`. -/
def memset : Proc :=
  proc ["s", "c", "n"] ["i"] memsetBody

def memcpyBody : Cmd :=
  "i" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "i") (V "n")) (
    "mem"⟦V "dest" + V "i"⟧ ::= BV.cast 8 (A "mem" (V "src" + V "i")) ;;
    "i" ::= BV.add 64 (V "i") 1)

/-- `void *memcpy(void *dest, const void *src, size_t n)`, forwards. -/
def memcpy : Proc :=
  proc ["dest", "src", "n"] ["i"] memcpyBody

def memmoveBody : Cmd :=
  IF (V "dest" <=? V "src") (
    "i" ::= BV.lit 64 0 ;;
    WHILE (BV.ult 64 (V "i") (V "n")) (
      "mem"⟦V "dest" + V "i"⟧ ::= BV.cast 8 (A "mem" (V "src" + V "i")) ;;
      "i" ::= BV.add 64 (V "i") 1)) (
    "i" ::= V "n" ;;
    WHILE (BV.ult 64 0 (V "i")) (
      "i" ::= BV.sub 64 (V "i") 1 ;;
      "mem"⟦V "dest" + V "i"⟧ ::= BV.cast 8 (A "mem" (V "src" + V "i"))))

/-- `void *memmove(void *dest, const void *src, size_t n)`. -/
def memmove : Proc :=
  proc ["dest", "src", "n"] ["i"] memmoveBody

def cellcpyBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    "mem"⟦V "dest" + V "i"⟧ ::= A "mem" (V "src" + V "i") ;;
    "i" ::= V "i" + 1)

/-- Copy `n` cells unchanged. In the cell model an element wider than a byte is one cell, so a C copy of `n * sizeof(T)` bytes over `T` elements is a copy of `n` cells; a transcription doing so states the division. -/
def cellcpy : Proc :=
  proc ["dest", "src", "n"] ["i"] cellcpyBody

def mallocBody : Cmd :=
  "base" ::= CALL "arena_alloc" [V "size"] ;;
  IF (V "base" <? 0) (RETURN 0) (RETURN (V "base"))

/-- `void *malloc(size_t size)`: a fresh block of `size` cells, or null (0) when the arena is exhausted. -/
def malloc : Proc :=
  proc ["size"] ["base"] mallocBody

def freeBody : Cmd :=
  SKIP

/-- `void free(void *ptr)`: nothing is reclaimed. -/
def free : Proc :=
  proc ["ptr"] [] freeBody

def realloc_sizedBody : Cmd :=
  "base" ::= CALL "malloc" [V "size"] ;;
  WHEN (V "base" ==? 0) (RETURN 0) ;;
  IF (V "old" <? V "size") ("n" ::= V "old") ("n" ::= V "size") ;;
  WHEN (V "ptr" >? 0) (CALL "cellcpy" [V "base", V "ptr", V "n"]) ;;
  RETURN (V "base")

/-- `void *realloc(void *ptr, size_t size)` in cells, for a block that held `old` cells: a fresh block holding the first `min old size` cells of the old one, or null with the old block untouched. C's `realloc` does not take the old size; the transcriptions that call it pass the size they track, and say so. -/
def realloc_sized : Proc :=
  proc ["ptr", "old", "size"] ["base", "n"] realloc_sizedBody

end LHL.Bench.Clib.Memory
