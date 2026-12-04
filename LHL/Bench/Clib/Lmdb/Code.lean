/-
  SPDX-License-Identifier: OLDAP-2.8

  LMDB (mdb.master3, 253ba52): the ID lists of `midl.c`.

  The transcribed C functions as LHL procedures, and the drivers of the
  library's claim as LHL programs.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  An `MDB_ID` is a `size_t`, one cell holding a 64-bit pattern.  An
  `MDB_IDL` points at its count cell `ids[0]`, the IDs are
  `ids[1..ids[0]]` in decreasing order, and a list from `mdb_midl_alloc`
  has its capacity in `ids[-1]`; an `MDB_ID2` is two cells (`mid`, `mptr`),
  an `MDB_ID2L` an array of them, element 0 holding the count.
  `MDB_IDL_LOGN` is the parameter `logn` of the procedures that read it
  (`umMax logn` is `MDB_IDL_UM_MAX`).  `int` values are 32-bit
  two's-complement patterns, `size_t` 64-bit.
-/
import LHL.Core
import LHL.Notation
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Lmdb

/-- `MDB_IDL_UM_MAX` = `MDB_IDL_UM_SIZE - 1` = `(1 << (MDB_IDL_LOGN + 1)) - 1`, with
`MDB_IDL_LOGN` the parameter `logn` (midl.h:59-66; liblmdb builds with 16). -/
def umMax (logn : Nat) : Int := 2 ^ (logn + 1) - 1

def mdb_midl_searchBody : Cmd :=
  "base" ::= BV.lit 32 0 ;;
  "cursor" ::= BV.lit 32 1 ;;
  "val" ::= 0 ;;
  "n" ::= BV.cast 32 (A "mem" (V "ids")) ;;
  WHILE (BV.ult 32 0 (V "n")) (
    "pivot" ::= BV.lshr 32 (V "n") 1 ;;
    "cursor" ::= BV.add 32 (BV.add 32 (V "base") (V "pivot")) 1 ;;
    IF (BV.ult 64 (A "mem" (V "ids" + V "cursor")) (V "id")) (
      "val" ::= (Expr.lit (-1))) (
      IF (BV.ult 64 (V "id") (A "mem" (V "ids" + V "cursor"))) ("val" ::= 1) ("val" ::= 0)) ;;
    IF (BV.slt 32 (V "val") 0) (
      "n" ::= V "pivot") (
      IF (BV.slt 32 0 (V "val")) (
        "base" ::= V "cursor" ;;
        "n" ::= BV.sub 32 (V "n") (BV.add 32 (V "pivot") 1)) (
        RETURN (V "cursor")))) ;;
  WHEN (BV.slt 32 0 (V "val")) ("cursor" ::= BV.add 32 (V "cursor") 1) ;;
  RETURN (V "cursor")

/-- midl.c:34-67. Binary search in a list sorted in decreasing order: the position of `id` if found, otherwise the first position whose ID is below `id`. -/
def mdb_midl_search : Proc :=
  proc ["ids", "id"] ["base", "cursor", "val", "n", "pivot"] mdb_midl_searchBody

def mdb_midl_allocBody : Cmd :=
  "ids" ::= CALL "malloc" [BV.cast 64 (BV.xor 32 (BV.add 32 (V "num") 2) 2147483648 - 2147483648)] ;;
  WHEN (V "ids" !=? 0) (
    "mem"⟦V "ids"⟧ ::= BV.cast 64 (V "num") ;;
    "ids" ::= V "ids" + 1 ;;
    "mem"⟦V "ids"⟧ ::= BV.lit 64 0) ;;
  RETURN (V "ids")

/-- midl.c:104-112. `malloc((num+2) * sizeof(MDB_ID))`: `num + 2` cells, the `int` sum converted to `size_t`. -/
def mdb_midl_alloc : Proc :=
  proc ["num"] ["ids"] mdb_midl_allocBody

def mdb_midl_freeBody : Cmd :=
  WHEN (V "ids" !=? 0) (CALL "free" [V "ids" - 1])

/-- midl.c:114-118. -/
def mdb_midl_free : Proc :=
  proc ["ids"] [] mdb_midl_freeBody

def mdb_midl_shrinkBody (logn : Nat) : Cmd :=
  "ids" ::= A "mem" (V "idp") ;;
  "ids" ::= V "ids" - 1 ;;
  WHEN (BV.ult 64 (Expr.lit (umMax logn)) (A "mem" (V "ids"))) (
    "ids" ::= CALL "realloc_sized" [V "ids", A "mem" (V "ids") + 2, (Expr.lit (umMax logn + 2))] ;;
    WHEN (V "ids" !=? 0) (
      "mem"⟦V "ids"⟧ ::= BV.lit 64 (umMax logn) ;;
      "ids" ::= V "ids" + 1 ;;
      "mem"⟦V "idp"⟧ ::= V "ids"))

/-- midl.c:120-129. `*(--ids) > MDB_IDL_UM_MAX` compares `size_t`s; the `realloc` happens only when it holds, and a failed one leaves the list as it was. -/
def mdb_midl_shrink (logn : Nat) : Proc :=
  proc ["idp"] ["ids"] (mdb_midl_shrinkBody logn)

def mdb_midl_growBody : Cmd :=
  "idn" ::= A "mem" (V "idp") - 1 ;;
  "idn" ::= CALL "realloc_sized" [V "idn", A "mem" (V "idn") + 2, BV.add 64 (BV.add 64 (A "mem" (V "idn")) (BV.cast 64 (V "num"))) 2] ;;
  WHEN (V "idn" ==? 0) (RETURN 12) ;;
  "mem"⟦V "idn"⟧ ::= BV.add 64 (A "mem" (V "idn")) (BV.cast 64 (V "num")) ;;
  "idn" ::= V "idn" + 1 ;;
  "mem"⟦V "idp"⟧ ::= V "idn" ;;
  RETURN 0

/-- midl.c:131-141, `static`. `*idn + num + 2` converts the `int` `num` to `size_t`. -/
def mdb_midl_grow : Proc :=
  proc ["idp", "num"] ["idn"] mdb_midl_growBody

def mdb_midl_needBody : Cmd :=
  "ids" ::= A "mem" (V "idp") ;;
  "num" ::= BV.cast 32 (BV.add 64 (V "num") (A "mem" (V "ids"))) ;;
  WHEN (BV.ult 64 (A "mem" (V "ids" - 1)) (V "num")) (
    "num" ::= BV.band 32 (BV.add 32 (BV.add 32 (V "num") (BV.udiv 32 (V "num") 4)) (256 + 2)) (BV.lit 32 (-256)) ;;
    "ids" ::= CALL "realloc_sized" [V "ids" - 1, A "mem" (V "ids" - 1) + 2, V "num"] ;;
    WHEN (V "ids" ==? 0) (RETURN 12) ;;
    "mem"⟦V "ids"⟧ ::= BV.sub 32 (V "num") 2 ;;
    "ids" ::= V "ids" + 1 ;;
    "mem"⟦V "idp"⟧ ::= V "ids") ;;
  RETURN 0

/-- midl.c:143-155. `num += ids[0]` adds in `size_t` and stores back to `unsigned`; the rounding is `unsigned` arithmetic, `-256` converted to `unsigned`. -/
def mdb_midl_need : Proc :=
  proc ["idp", "num"] ["ids"] mdb_midl_needBody

def mdb_midl_appendBody (logn : Nat) : Cmd :=
  "ids" ::= A "mem" (V "idp") ;;
  WHEN (BV.ule 64 (A "mem" (V "ids" - 1)) (A "mem" (V "ids"))) (
    "rc" ::= CALL "mdb_midl_grow" [V "idp", (Expr.lit (umMax logn))] ;;
    WHEN (V "rc" !=? 0) (RETURN 12) ;;
    "ids" ::= A "mem" (V "idp")) ;;
  "mem"⟦V "ids"⟧ ::= BV.add 64 (A "mem" (V "ids")) 1 ;;
  "mem"⟦V "ids" + A "mem" (V "ids")⟧ ::= V "id" ;;
  RETURN 0

/-- midl.c:157-169. -/
def mdb_midl_append (logn : Nat) : Proc :=
  proc ["idp", "id"] ["ids", "rc"] (mdb_midl_appendBody logn)

def mdb_midl_append_listBody : Cmd :=
  "ids" ::= A "mem" (V "idp") ;;
  WHEN (BV.ule 64 (A "mem" (V "ids" - 1)) (BV.add 64 (A "mem" (V "ids")) (A "mem" (V "app")))) (
    "rc" ::= CALL "mdb_midl_grow" [V "idp", BV.xor 32 (A "mem" (V "app")) 2147483648 - 2147483648] ;;
    WHEN (V "rc" !=? 0) (RETURN 12) ;;
    "ids" ::= A "mem" (V "idp")) ;;
  CALL "cellcpy" [V "ids" + BV.add 64 (A "mem" (V "ids")) 1, V "app" + 1, A "mem" (V "app")] ;;
  "mem"⟦V "ids"⟧ ::= BV.add 64 (A "mem" (V "ids")) (A "mem" (V "app")) ;;
  RETURN 0

/-- midl.c:171-183. `mdb_midl_grow(idp, app[0])` converts `app[0]` to `int`. -/
def mdb_midl_append_list : Proc :=
  proc ["idp", "app"] ["ids", "rc"] mdb_midl_append_listBody

def mdb_midl_append_rangeBody (logn : Nat) : Cmd :=
  "ids" ::= A "mem" (V "idp") ;;
  "len" ::= A "mem" (V "ids") ;;
  WHEN (BV.ult 64 (A "mem" (V "ids" - 1)) (BV.add 64 (V "len") (V "n"))) (
    "rc" ::= CALL "mdb_midl_grow" [V "idp", BV.xor 32 (BV.bor 32 (V "n") (Expr.lit (umMax logn))) 2147483648 - 2147483648] ;;
    WHEN (V "rc" !=? 0) (RETURN 12) ;;
    "ids" ::= A "mem" (V "idp")) ;;
  "mem"⟦V "ids"⟧ ::= BV.add 64 (V "len") (V "n") ;;
  "ids" ::= V "ids" + V "len" ;;
  WHILE (!? (BV.eq 32 (V "n") 0)) (
    "mem"⟦V "ids" + V "n"⟧ ::= V "id" ;;
    "n" ::= BV.sub 32 (V "n") 1 ;;
    "id" ::= BV.add 64 (V "id") 1) ;;
  RETURN 0

/-- midl.c:185-199. `n | MDB_IDL_UM_MAX` is `unsigned`, converted to `int` for `mdb_midl_grow`; the IDs `id+n-1, ..., id` fill `ids[len+1..len+n]`. -/
def mdb_midl_append_range (logn : Nat) : Proc :=
  proc ["idp", "id", "n"] ["ids", "len", "rc"] (mdb_midl_append_rangeBody logn)

def mdb_midl_xmergeBody : Cmd :=
  "i" ::= A "mem" (V "merge") ;;
  "j" ::= A "mem" (V "idl") ;;
  "k" ::= BV.add 64 (V "i") (V "j") ;;
  "total" ::= V "k" ;;
  "mem"⟦V "idl"⟧ ::= BV.lit 64 (-1) ;;
  "old_id" ::= A "mem" (V "idl" + V "j") ;;
  WHILE (!? (BV.eq 64 (V "i") 0)) (
    "merge_id" ::= A "mem" (V "merge" + V "i") ;;
    "i" ::= BV.sub 64 (V "i") 1 ;;
    WHILE (BV.ult 64 (V "old_id") (V "merge_id")) (
      "mem"⟦V "idl" + V "k"⟧ ::= V "old_id" ;;
      "k" ::= BV.sub 64 (V "k") 1 ;;
      "j" ::= BV.sub 64 (V "j") 1 ;;
      "old_id" ::= A "mem" (V "idl" + V "j")) ;;
    "mem"⟦V "idl" + V "k"⟧ ::= V "merge_id" ;;
    "k" ::= BV.sub 64 (V "k") 1) ;;
  "mem"⟦V "idl"⟧ ::= V "total"

/-- midl.c:201-213. Merge `merge` into `idl`, both sorted in decreasing order, from the smallest IDs up; `idl[0] = (MDB_ID)-1` stops the scan of `idl`. The destination must have room for both lists. -/
def mdb_midl_xmerge : Proc :=
  proc ["idl", "merge"] ["old_id", "merge_id", "i", "j", "k", "total"] mdb_midl_xmergeBody

def mdb_midl_sortBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "istack" ::= CALL "arena_alloc" [64] ;;
  WHEN (V "istack" <? 0) FAIL ;;
  "ir" ::= BV.xor 32 (A "mem" (V "ids")) 2147483648 - 2147483648 ;;
  "l" ::= 1 ;;
  "jstack" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (BV.slt 32 (BV.xor 32 (BV.sub 32 (V "ir") (V "l")) 2147483648 - 2147483648) 8) (
      "j" ::= BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648 ;;
      WHILE (BV.sle 32 (V "j") (V "ir")) (
        "a" ::= A "mem" (V "ids" + V "j") ;;
        "i" ::= BV.xor 32 (BV.sub 32 (V "j") 1) 2147483648 - 2147483648 ;;
        WHILE (BV.sle 32 1 (V "i") &&? !? (BV.ule 64 (V "a") (A "mem" (V "ids" + V "i")))) (
          "mem"⟦V "ids" + (BV.xor 32 (BV.add 32 (V "i") 1) 2147483648 - 2147483648)⟧ ::= A "mem" (V "ids" + V "i") ;;
          "i" ::= BV.xor 32 (BV.sub 32 (V "i") 1) 2147483648 - 2147483648) ;;
        "mem"⟦V "ids" + (BV.xor 32 (BV.add 32 (V "i") 1) 2147483648 - 2147483648)⟧ ::= V "a" ;;
        "j" ::= BV.xor 32 (BV.add 32 (V "j") 1) 2147483648 - 2147483648) ;;
      IF (V "jstack" ==? 0) (
        "go" ::= 0) (
        "ir" ::= A "mem" (V "istack" + V "jstack") ;;
        "jstack" ::= BV.xor 32 (BV.sub 32 (V "jstack") 1) 2147483648 - 2147483648 ;;
        "l" ::= A "mem" (V "istack" + V "jstack") ;;
        "jstack" ::= BV.xor 32 (BV.sub 32 (V "jstack") 1) 2147483648 - 2147483648)) (
      "k" ::= BV.xor 32 (BV.ashr 32 (BV.add 32 (V "l") (V "ir")) 1) 2147483648 - 2147483648 ;;
      ("itmp" ::= A "mem" (V "ids" + V "k") ;;
       "mem"⟦V "ids" + V "k"⟧ ::= A "mem" (V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)) ;;
       "mem"⟦V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)⟧ ::= V "itmp") ;;
      WHEN (BV.ult 64 (A "mem" (V "ids" + V "l")) (A "mem" (V "ids" + V "ir"))) (
        "itmp" ::= A "mem" (V "ids" + V "l") ;;
        "mem"⟦V "ids" + V "l"⟧ ::= A "mem" (V "ids" + V "ir") ;;
        "mem"⟦V "ids" + V "ir"⟧ ::= V "itmp") ;;
      WHEN (BV.ult 64 (A "mem" (V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648))) (A "mem" (V "ids" + V "ir"))) (
        "itmp" ::= A "mem" (V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)) ;;
        "mem"⟦V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)⟧ ::= A "mem" (V "ids" + V "ir") ;;
        "mem"⟦V "ids" + V "ir"⟧ ::= V "itmp") ;;
      WHEN (BV.ult 64 (A "mem" (V "ids" + V "l")) (A "mem" (V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)))) (
        "itmp" ::= A "mem" (V "ids" + V "l") ;;
        "mem"⟦V "ids" + V "l"⟧ ::= A "mem" (V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)) ;;
        "mem"⟦V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)⟧ ::= V "itmp") ;;
      "i" ::= BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648 ;;
      "j" ::= V "ir" ;;
      "a" ::= A "mem" (V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)) ;;
      "scan" ::= 1 ;;
      WHILE (V "scan" ==? 1) (
        "i" ::= BV.xor 32 (BV.add 32 (V "i") 1) 2147483648 - 2147483648 ;;
        WHILE (BV.ult 64 (V "a") (A "mem" (V "ids" + V "i"))) (
          "i" ::= BV.xor 32 (BV.add 32 (V "i") 1) 2147483648 - 2147483648) ;;
        "j" ::= BV.xor 32 (BV.sub 32 (V "j") 1) 2147483648 - 2147483648 ;;
        WHILE (BV.ult 64 (A "mem" (V "ids" + V "j")) (V "a")) (
          "j" ::= BV.xor 32 (BV.sub 32 (V "j") 1) 2147483648 - 2147483648) ;;
        IF (BV.slt 32 (V "j") (V "i")) (
          "scan" ::= 0) (
          "itmp" ::= A "mem" (V "ids" + V "i") ;;
          "mem"⟦V "ids" + V "i"⟧ ::= A "mem" (V "ids" + V "j") ;;
          "mem"⟦V "ids" + V "j"⟧ ::= V "itmp")) ;;
      "mem"⟦V "ids" + (BV.xor 32 (BV.add 32 (V "l") 1) 2147483648 - 2147483648)⟧ ::= A "mem" (V "ids" + V "j") ;;
      "mem"⟦V "ids" + V "j"⟧ ::= V "a" ;;
      "jstack" ::= BV.xor 32 (BV.add 32 (V "jstack") 2) 2147483648 - 2147483648 ;;
      IF (BV.sle 32 (BV.xor 32 (BV.sub 32 (V "j") (V "l")) 2147483648 - 2147483648) (BV.xor 32 (BV.add 32 (BV.xor 32 (BV.sub 32 (V "ir") (V "i")) 2147483648 - 2147483648) 1) 2147483648 - 2147483648)) (
        "mem"⟦V "istack" + V "jstack"⟧ ::= V "ir" ;;
        "mem"⟦V "istack" + (BV.xor 32 (BV.sub 32 (V "jstack") 1) 2147483648 - 2147483648)⟧ ::= V "i" ;;
        "ir" ::= BV.xor 32 (BV.sub 32 (V "j") 1) 2147483648 - 2147483648) (
        "mem"⟦V "istack" + V "jstack"⟧ ::= BV.xor 32 (BV.sub 32 (V "j") 1) 2147483648 - 2147483648 ;;
        "mem"⟦V "istack" + (BV.xor 32 (BV.sub 32 (V "jstack") 1) 2147483648 - 2147483648)⟧ ::= V "l" ;;
        "l" ::= V "i"))) ;;
  G "heap_top" ::= V "mark"

/-- midl.c:220-279. Quicksort into decreasing order, median of three, with an explicit stack of the larger parts, and insertion sort below `SMALL`. -/
def mdb_midl_sort : Proc :=
  proc ["ids"] ["mark", "istack", "i", "j", "k", "l", "ir", "jstack", "a", "itmp", "go", "scan"] mdb_midl_sortBody

def mdb_mid2l_searchBody : Cmd :=
  "base" ::= BV.lit 32 0 ;;
  "cursor" ::= BV.lit 32 1 ;;
  "val" ::= 0 ;;
  "n" ::= BV.cast 32 (A "mem" (V "ids")) ;;
  WHILE (BV.ult 32 0 (V "n")) (
    "pivot" ::= BV.lshr 32 (V "n") 1 ;;
    "cursor" ::= BV.add 32 (BV.add 32 (V "base") (V "pivot")) 1 ;;
    IF (BV.ult 64 (V "id") (A "mem" (V "ids" + 2 * V "cursor" + 0))) (
      "val" ::= (Expr.lit (-1))) (
      IF (BV.ult 64 (A "mem" (V "ids" + 2 * V "cursor" + 0)) (V "id")) (
        "val" ::= 1) (
        "val" ::= 0)) ;;
    IF (BV.slt 32 (V "val") 0) (
      "n" ::= V "pivot") (
      IF (BV.slt 32 0 (V "val")) (
        "base" ::= V "cursor" ;;
        "n" ::= BV.sub 32 (V "n") (BV.add 32 (V "pivot") 1)) (
        RETURN (V "cursor")))) ;;
  WHEN (BV.slt 32 0 (V "val")) ("cursor" ::= BV.add 32 (V "cursor") 1) ;;
  RETURN (V "cursor")

/-- midl.c:281-314. Binary search in a list sorted by increasing `mid`: the position of `id` if found, otherwise the first position whose `mid` is above `id`. -/
def mdb_mid2l_search : Proc :=
  proc ["ids", "id"] ["base", "cursor", "val", "n", "pivot"] mdb_mid2l_searchBody

def mdb_mid2l_insertBody (logn : Nat) : Cmd :=
  "x" ::= CALL "mdb_mid2l_search" [V "ids", A "mem" (V "id" + 0)] ;;
  WHEN (BV.ult 32 (V "x") 1) (RETURN (Expr.lit (-2))) ;;
  WHEN (BV.ule 64 (V "x") (A "mem" (V "ids")) &&? BV.eq 64 (A "mem" (V "ids" + 2 * V "x" + 0)) (A "mem" (V "id" + 0))) (
    RETURN (Expr.lit (-1))) ;;
  IF (BV.ule 64 (Expr.lit (umMax logn)) (A "mem" (V "ids"))) (
    RETURN (Expr.lit (-2))) (
    "mem"⟦V "ids"⟧ ::= BV.add 64 (A "mem" (V "ids")) 1 ;;
    "i" ::= BV.cast 32 (A "mem" (V "ids")) ;;
    WHILE (BV.ult 32 (V "x") (V "i")) (
      ("mem"⟦V "ids" + 2 * V "i" + 0⟧ ::= A "mem" (V "ids" + 2 * BV.sub 32 (V "i") 1 + 0) ;;
       "mem"⟦V "ids" + 2 * V "i" + 1⟧ ::= A "mem" (V "ids" + 2 * BV.sub 32 (V "i") 1 + 1)) ;;
      "i" ::= BV.sub 32 (V "i") 1) ;;
    "mem"⟦V "ids" + 2 * V "x" + 0⟧ ::= A "mem" (V "id" + 0) ;;
    "mem"⟦V "ids" + 2 * V "x" + 1⟧ ::= A "mem" (V "id" + 1)) ;;
  RETURN 0

/-- midl.c:316-345. `-1` when `id->mid` is present, `-2` when the list holds `MDB_IDL_UM_MAX` entries, otherwise the entry is inserted in order. -/
def mdb_mid2l_insert (logn : Nat) : Proc :=
  proc ["ids", "id"] ["x", "i"] (mdb_mid2l_insertBody logn)

def mdb_mid2l_appendBody (logn : Nat) : Cmd :=
  WHEN (BV.ule 64 (Expr.lit (umMax logn)) (A "mem" (V "ids"))) (RETURN (Expr.lit (-2))) ;;
  "mem"⟦V "ids"⟧ ::= BV.add 64 (A "mem" (V "ids")) 1 ;;
  ("mem"⟦V "ids" + 2 * A "mem" (V "ids") + 0⟧ ::= A "mem" (V "id" + 0) ;;
   "mem"⟦V "ids" + 2 * A "mem" (V "ids") + 1⟧ ::= A "mem" (V "id" + 1)) ;;
  RETURN 0

/-- midl.c:347-356. -/
def mdb_mid2l_append (logn : Nat) : Proc :=
  proc ["ids", "id"] [] (mdb_mid2l_appendBody logn)

/-- The library's procedures, by C name. -/
def procs (logn : Nat) : List (PName × Proc) := [
  (("mdb_midl_search" : PName), mdb_midl_search),
  (("mdb_midl_alloc" : PName), mdb_midl_alloc),
  (("mdb_midl_free" : PName), mdb_midl_free),
  (("mdb_midl_shrink" : PName), (mdb_midl_shrink logn)),
  (("mdb_midl_grow" : PName), mdb_midl_grow),
  (("mdb_midl_need" : PName), mdb_midl_need),
  (("mdb_midl_append" : PName), (mdb_midl_append logn)),
  (("mdb_midl_append_list" : PName), mdb_midl_append_list),
  (("mdb_midl_append_range" : PName), (mdb_midl_append_range logn)),
  (("mdb_midl_xmerge" : PName), mdb_midl_xmerge),
  (("mdb_midl_sort" : PName), mdb_midl_sort),
  (("mdb_mid2l_search" : PName), mdb_mid2l_search),
  (("mdb_mid2l_insert" : PName), (mdb_mid2l_insert logn)),
  (("mdb_mid2l_append" : PName), (mdb_mid2l_append logn)),
  (("arena_reset" : PName), Memory.arena_reset),
  (("arena_alloc" : PName), Memory.arena_alloc),
  (("memset" : PName), Memory.memset),
  (("memcpy" : PName), Memory.memcpy),
  (("memmove" : PName), Memory.memmove),
  (("cellcpy" : PName), Memory.cellcpy),
  (("malloc" : PName), Memory.malloc),
  (("free" : PName), Memory.free),
  (("realloc_sized" : PName), Memory.realloc_sized)]

/-- The global scalars. -/
def ints : List GVar := [("mem_cap" : GVar), ("heap_top" : GVar), ("ml_arena_base" : GVar), ("ml_slots" : GVar), ("ml_a" : GVar), ("ml_n" : GVar), ("ml_cap_a" : GVar), ("ml_key" : GVar), ("ml_b" : GVar), ("ml_cap_b" : GVar), ("ml_lo" : GVar), ("ml_cnt" : GVar), ("ml_cap_m" : GVar), ("ml_pairs" : GVar), ("ml_p" : GVar), ("ml_codes" : GVar), ("ml_codes2" : GVar), ("ml_ok" : GVar), ("ml_i" : GVar), ("ml_rc" : GVar), ("ml_list_a" : GVar), ("ml_pos" : GVar), ("ml_list_b" : GVar), ("ml_list_m" : GVar), ("ml_dirty" : GVar), ("ml_pos2" : GVar), ("ml_seq" : GVar)]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

def idListsProgramMain : Cmd :=
  CALL "arena_reset" [G "ml_arena_base"] ;;
  G "ml_ok" ::= 1 ;;
  ((("rv" ::= CALL "mdb_midl_alloc" [G "ml_cap_a"] ;;
     G "ml_list_a" ::= V "rv") ;;
    IF (G "ml_list_a" ==? 0) (G "ml_ok" ::= 0) ("mem"⟦G "ml_slots" + 0⟧ ::= G "ml_list_a")) ;;
   WHEN (G "ml_ok" ==? 1) (
     G "ml_i" ::= 0 ;;
     WHILE (G "ml_i" <? G "ml_n" &&? G "ml_ok" ==? 1) (
       (("rv" ::= CALL "mdb_midl_append" [G "ml_slots" + 0, A "mem" (G "ml_a" + G "ml_i")] ;;
         G "ml_rc" ::= V "rv") ;;
        WHEN (G "ml_rc" !=? 0) (G "ml_ok" ::= 0)) ;;
       G "ml_i" ::= G "ml_i" + 1)) ;;
   WHEN (G "ml_ok" ==? 1) (
     G "ml_list_a" ::= A "mem" (G "ml_slots" + 0) ;;
     CALL "mdb_midl_sort" [G "ml_list_a"] ;;
     "rv" ::= CALL "mdb_midl_search" [G "ml_list_a", G "ml_key"] ;;
     G "ml_pos" ::= V "rv")) ;;
  (WHEN (G "ml_ok" ==? 1) (
     ("rv" ::= CALL "mdb_midl_alloc" [G "ml_cap_b"] ;;
      G "ml_list_b" ::= V "rv") ;;
     IF (G "ml_list_b" ==? 0) (G "ml_ok" ::= 0) ("mem"⟦G "ml_slots" + 1⟧ ::= G "ml_list_b")) ;;
   WHEN (G "ml_ok" ==? 1) (
     ("rv" ::= CALL "mdb_midl_append_list" [G "ml_slots" + 1, G "ml_b"] ;;
      G "ml_rc" ::= V "rv") ;;
     WHEN (G "ml_rc" !=? 0) (G "ml_ok" ::= 0)) ;;
   WHEN (G "ml_ok" ==? 1) (
     ("rv" ::= CALL "mdb_midl_append_range" [G "ml_slots" + 1, G "ml_lo", G "ml_cnt"] ;;
      G "ml_rc" ::= V "rv") ;;
     WHEN (G "ml_rc" !=? 0) (G "ml_ok" ::= 0)) ;;
   WHEN (G "ml_ok" ==? 1) (
     G "ml_list_b" ::= A "mem" (G "ml_slots" + 1) ;;
     CALL "mdb_midl_sort" [G "ml_list_b"]) ;;
   WHEN (G "ml_ok" ==? 1) (
     ("rv" ::= CALL "mdb_midl_alloc" [G "ml_cap_m"] ;;
      G "ml_list_m" ::= V "rv") ;;
     IF (G "ml_list_m" ==? 0) (G "ml_ok" ::= 0) ("mem"⟦G "ml_slots" + 2⟧ ::= G "ml_list_m")) ;;
   WHEN (G "ml_ok" ==? 1) (
     ("rv" ::= CALL "mdb_midl_append_list" [G "ml_slots" + 2, G "ml_list_a"] ;;
      G "ml_rc" ::= V "rv") ;;
     WHEN (G "ml_rc" !=? 0) (G "ml_ok" ::= 0)) ;;
   WHEN (G "ml_ok" ==? 1) (
     ("rv" ::= CALL "mdb_midl_need" [G "ml_slots" + 2, BV.cast 32 (A "mem" (G "ml_list_b"))] ;;
      G "ml_rc" ::= V "rv") ;;
     WHEN (G "ml_rc" !=? 0) (G "ml_ok" ::= 0)) ;;
   WHEN (G "ml_ok" ==? 1) (
     G "ml_list_m" ::= A "mem" (G "ml_slots" + 2) ;;
     CALL "mdb_midl_xmerge" [G "ml_list_m", G "ml_list_b"] ;;
     CALL "mdb_midl_shrink" [G "ml_slots" + 1] ;;
     CALL "mdb_midl_free" [A "mem" (G "ml_slots" + 1)])) ;;
  WHEN (G "ml_ok" ==? 1) (
    ("rv" ::= CALL "malloc" [2 * (G "ml_p" + 1)] ;;
     G "ml_dirty" ::= V "rv") ;;
    IF (G "ml_dirty" ==? 0) (G "ml_ok" ::= 0) ("mem"⟦G "ml_dirty"⟧ ::= BV.lit 64 0)) ;;
  WHEN (G "ml_ok" ==? 1) (
    (G "ml_i" ::= 0 ;;
     WHILE (G "ml_i" <? G "ml_p") (
       ("rv" ::= CALL "mdb_mid2l_insert" [G "ml_dirty", G "ml_pairs" + 2 * G "ml_i"] ;;
        G "ml_rc" ::= V "rv") ;;
       "mem"⟦G "ml_codes" + G "ml_i"⟧ ::= G "ml_rc" ;;
       G "ml_i" ::= G "ml_i" + 1)) ;;
    "rv" ::= CALL "mdb_mid2l_search" [G "ml_dirty", G "ml_key"] ;;
    G "ml_pos2" ::= V "rv") ;;
  WHEN (G "ml_ok" ==? 1) (
    ("rv" ::= CALL "malloc" [2 * (G "ml_p" + 1)] ;;
     G "ml_seq" ::= V "rv") ;;
    IF (G "ml_seq" ==? 0) (G "ml_ok" ::= 0) ("mem"⟦G "ml_seq"⟧ ::= BV.lit 64 0)) ;;
  WHEN (G "ml_ok" ==? 1) (
    G "ml_i" ::= 0 ;;
    WHILE (G "ml_i" <? G "ml_p") (
      ("rv" ::= CALL "mdb_mid2l_append" [G "ml_seq", G "ml_pairs" + 2 * G "ml_i"] ;;
       G "ml_rc" ::= V "rv") ;;
      "mem"⟦G "ml_codes2" + G "ml_i"⟧ ::= G "ml_rc" ;;
      G "ml_i" ::= G "ml_i" + 1))

def idListsProgram (logn : Nat) : Program where
  ints := ints
  arrays := arrays
  procs := ("main", proc [] ["rv"] idListsProgramMain) :: procs logn
  main := "main"

end LHL.Bench.Clib.Lmdb
