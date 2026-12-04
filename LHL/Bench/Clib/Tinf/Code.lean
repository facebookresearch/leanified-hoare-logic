/-
  SPDX-License-Identifier: Zlib

  tinf 1.2.1: a small inflate (zlib decoder).

  The transcribed C functions as LHL procedures, and the drivers of the
  library's claim as LHL programs.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  `struct tinf_tree` and `struct tinf_data` are blocks of `mem` cells in
  declaration order (`unsigned short symbols[288]` is 288 cells).  LP64:
  `unsigned char`, `unsigned short`, `unsigned int` are 8, 16, 32 bits,
  `int` a 32-bit two's-complement pattern, `unsigned long` 64 bits; a
  pointer is a cell offset, cell zero is null.  The static tables of
  `tinflate.c` live at fixed addresses of `mem` after cell zero.
-/
import LHL.Core
import LHL.Notation
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Tinf

def read_be32Body : Cmd :=
  RETURN (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "p"))) 24) (BV.shl 32 (BV.cast 8 (A "mem" (V "p" + 1))) 16)) (BV.shl 32 (BV.cast 8 (A "mem" (V "p" + 2))) 8)) (BV.cast 8 (A "mem" (V "p" + 3))))

/-- tinfzlib.c:28-34. -/
def read_be32 : Proc :=
  proc ["p"] [] read_be32Body

def tinf_zlib_uncompressBody : Cmd :=
  "src" ::= V "source" ;;
  "dst" ::= V "dest" ;;
  WHEN (BV.ult 32 (V "sourceLen") 6) (RETURN (Expr.lit (-3))) ;;
  "cmf" ::= BV.cast 8 (A "mem" (V "src")) ;;
  "flg" ::= BV.cast 8 (A "mem" (V "src" + 1)) ;;
  WHEN (!? (BV.eq 32 (BV.urem 32 (BV.add 32 (BV.mul 32 256 (V "cmf")) (V "flg")) 31) 0)) (
    RETURN (Expr.lit (-3))) ;;
  WHEN (!? (BV.eq 32 (BV.band 32 (V "cmf") 15) 8)) (RETURN (Expr.lit (-3))) ;;
  WHEN (BV.slt 32 7 (BV.lshr 32 (V "cmf") 4)) (RETURN (Expr.lit (-3))) ;;
  WHEN (!? (BV.eq 32 (BV.band 32 (V "flg") 32) 0)) (RETURN (Expr.lit (-3))) ;;
  "a32" ::= CALL "read_be32" [V "src" + BV.sub 32 (V "sourceLen") 4] ;;
  "res" ::= CALL "tinf_uncompress" [V "dst", V "destLen", V "src" + 2, BV.sub 32 (V "sourceLen") 6] ;;
  WHEN (V "res" !=? 0) (RETURN (Expr.lit (-3))) ;;
  "sum" ::= CALL "tinf_adler32" [V "dst", BV.cast 32 (A "mem" (V "destLen"))] ;;
  WHEN (!? (BV.eq 32 (V "a32") (V "sum"))) (RETURN (Expr.lit (-3))) ;;
  RETURN 0

/-- tinfzlib.c:36-95. -/
def tinf_zlib_uncompress : Proc :=
  proc ["dest", "destLen", "source", "sourceLen"] ["src", "dst", "a32", "res", "cmf", "flg", "sum"] tinf_zlib_uncompressBody

def read_le16Body : Cmd :=
  RETURN (BV.bor 32 (BV.cast 8 (A "mem" (V "p"))) (BV.shl 32 (BV.cast 8 (A "mem" (V "p" + 1))) 8))

/-- tinflate.c:60-64. -/
def read_le16 : Proc :=
  proc ["p"] [] read_le16Body

def tinf_build_fixed_treesBody : Cmd :=
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") 16) (
    "mem"⟦V "lt" + 0 + (BV.cast 32 (V "i" + 2147483648) - 2147483648)⟧ ::= BV.lit 16 0 ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "mem"⟦V "lt" + 0 + 7⟧ ::= BV.lit 16 24 ;;
  "mem"⟦V "lt" + 0 + 8⟧ ::= BV.lit 16 152 ;;
  "mem"⟦V "lt" + 0 + 9⟧ ::= BV.lit 16 112 ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") 24) (
    "mem"⟦V "lt" + 16 + (BV.cast 32 (V "i" + 2147483648) - 2147483648)⟧ ::= BV.cast 16 (BV.add 32 256 (V "i")) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") 144) (
    "mem"⟦V "lt" + 16 + (BV.cast 32 (BV.add 32 24 (V "i") + 2147483648) - 2147483648)⟧ ::= BV.cast 16 (V "i") ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") 8) (
    "mem"⟦V "lt" + 16 + (BV.cast 32 (BV.add 32 (24 + 144) (V "i") + 2147483648) - 2147483648)⟧ ::= BV.cast 16 (BV.add 32 280 (V "i")) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") 112) (
    "mem"⟦V "lt" + 16 + (BV.cast 32 (BV.add 32 (24 + 144 + 8) (V "i") + 2147483648) - 2147483648)⟧ ::= BV.cast 16 (BV.add 32 144 (V "i")) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "mem"⟦V "lt" + 304⟧ ::= BV.lit 32 285 ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") 16) (
    "mem"⟦V "dt" + 0 + (BV.cast 32 (V "i" + 2147483648) - 2147483648)⟧ ::= BV.lit 16 0 ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "mem"⟦V "dt" + 0 + 5⟧ ::= BV.lit 16 32 ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 (V "i") 32) (
    "mem"⟦V "dt" + 16 + (BV.cast 32 (V "i" + 2147483648) - 2147483648)⟧ ::= BV.cast 16 (V "i") ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "mem"⟦V "dt" + 304⟧ ::= BV.lit 32 29

/-- tinflate.c:66-107. -/
def tinf_build_fixed_trees : Proc :=
  proc ["lt", "dt"] ["i"] tinf_build_fixed_treesBody

def tinf_build_treeBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "offs" ::= CALL "arena_alloc" [16] ;;
  WHEN (V "offs" <? 0) FAIL ;;
  WHEN (!? (BV.ule 32 (V "num") 288)) FAIL ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "i") 16) (
    "mem"⟦V "t" + 0 + V "i"⟧ ::= BV.lit 16 0 ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "mem"⟦V "t" + 304⟧ ::= BV.lit 32 (-1) ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "i") (V "num")) (
    WHEN (!? (BV.sle 32 (BV.cast 8 (A "mem" (V "lengths" + V "i"))) 15)) FAIL ;;
    WHEN (!? (BV.eq 32 (BV.cast 8 (A "mem" (V "lengths" + V "i"))) 0)) (
      "mem"⟦V "t" + 304⟧ ::= BV.cast 32 (V "i") ;;
      "mem"⟦V "t" + 0 + BV.cast 8 (A "mem" (V "lengths" + V "i"))⟧ ::= BV.add 16 (BV.cast 16 (A "mem" (V "t" + 0 + BV.cast 8 (A "mem" (V "lengths" + V "i"))))) 1) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "available" ::= BV.lit 32 1 ;;
  "num_codes" ::= BV.lit 32 0 ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "i") 16) (
    "used" ::= BV.cast 16 (A "mem" (V "t" + 0 + V "i")) ;;
    WHEN (BV.ult 32 (V "available") (V "used")) (
      G "heap_top" ::= V "mark" ;;
      RETURN (Expr.lit (-3))) ;;
    "available" ::= BV.mul 32 2 (BV.sub 32 (V "available") (V "used")) ;;
    "mem"⟦V "offs" + V "i"⟧ ::= BV.cast 16 (V "num_codes") ;;
    "num_codes" ::= BV.add 32 (V "num_codes") (V "used") ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  WHEN (BV.ult 32 1 (V "num_codes") &&? BV.ult 32 0 (V "available") ||? BV.eq 32 (V "num_codes") 1 &&? !? (BV.eq 32 (BV.cast 16 (A "mem" (V "t" + 0 + 1))) 1)) (
    G "heap_top" ::= V "mark" ;;
    RETURN (Expr.lit (-3))) ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "i") (V "num")) (
    WHEN (!? (BV.eq 32 (BV.cast 8 (A "mem" (V "lengths" + V "i"))) 0)) (
      "at" ::= BV.cast 16 (A "mem" (V "offs" + BV.cast 8 (A "mem" (V "lengths" + V "i")))) ;;
      "mem"⟦V "offs" + BV.cast 8 (A "mem" (V "lengths" + V "i"))⟧ ::= BV.add 16 (V "at") 1 ;;
      "mem"⟦V "t" + 16 + V "at"⟧ ::= BV.cast 16 (V "i")) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  WHEN (BV.eq 32 (V "num_codes") 1) (
    "mem"⟦V "t" + 0 + 1⟧ ::= BV.lit 16 2 ;;
    "mem"⟦V "t" + 16 + 1⟧ ::= BV.cast 16 (BV.add 32 (BV.cast 32 (A "mem" (V "t" + 304))) 1)) ;;
  G "heap_top" ::= V "mark" ;;
  RETURN 0

/-- tinflate.c:109-174. -/
def tinf_build_tree : Proc :=
  proc ["t", "lengths", "num"] ["mark", "offs", "i", "num_codes", "available", "used", "at"] tinf_build_treeBody

def tinf_refillBody : Cmd :=
  WHEN (!? (BV.sle 32 0 (V "num") &&? BV.sle 32 (V "num") 32)) FAIL ;;
  WHILE (BV.slt 32 (BV.cast 32 (A "mem" (V "d" + 3))) (V "num")) (
    IF (A "mem" (V "d" + 0) !=? A "mem" (V "d" + 1)) (
      "mem"⟦V "d" + 2⟧ ::= BV.bor 32 (BV.cast 32 (A "mem" (V "d" + 2))) (BV.shl 32 (BV.cast 8 (A "mem" (A "mem" (V "d" + 0)))) (BV.cast 32 (A "mem" (V "d" + 3)))) ;;
      "mem"⟦V "d" + 0⟧ ::= A "mem" (V "d" + 0) + 1) (
      "mem"⟦V "d" + 4⟧ ::= BV.lit 32 1) ;;
    "mem"⟦V "d" + 3⟧ ::= BV.add 32 (BV.cast 32 (A "mem" (V "d" + 3))) 8) ;;
  WHEN (!? (BV.sle 32 (BV.cast 32 (A "mem" (V "d" + 3))) 32)) FAIL

/-- tinflate.c:178-194. -/
def tinf_refill : Proc :=
  proc ["d", "num"] [] tinf_refillBody

def tinf_getbits_no_refillBody : Cmd :=
  WHEN (!? (BV.sle 32 0 (V "num") &&? BV.sle 32 (V "num") (BV.cast 32 (A "mem" (V "d" + 3))))) (
    FAIL) ;;
  "bits" ::= BV.cast 32 (BV.band 64 (BV.cast 32 (A "mem" (V "d" + 2))) (BV.sub 64 (BV.shl 64 1 (V "num")) 1)) ;;
  "mem"⟦V "d" + 2⟧ ::= BV.lshr 32 (BV.cast 32 (A "mem" (V "d" + 2))) (V "num") ;;
  "mem"⟦V "d" + 3⟧ ::= BV.sub 32 (BV.cast 32 (A "mem" (V "d" + 3))) (V "num") ;;
  RETURN (V "bits")

/-- tinflate.c:196-210. -/
def tinf_getbits_no_refill : Proc :=
  proc ["d", "num"] ["bits"] tinf_getbits_no_refillBody

def tinf_getbitsBody : Cmd :=
  CALL "tinf_refill" [V "d", V "num"] ;;
  "bits" ::= CALL "tinf_getbits_no_refill" [V "d", V "num"] ;;
  RETURN (V "bits")

/-- tinflate.c:213-217. -/
def tinf_getbits : Proc :=
  proc ["d", "num"] ["bits"] tinf_getbitsBody

def tinf_getbits_baseBody : Cmd :=
  "bits" ::= BV.lit 32 0 ;;
  WHEN (!? (BV.eq 32 (V "num") 0)) ("bits" ::= CALL "tinf_getbits" [V "d", V "num"]) ;;
  RETURN (BV.add 32 (V "base") (V "bits"))

/-- tinflate.c:220-223. `num ? tinf_getbits(d, num) : 0` is an `unsigned int`, so `base` is converted and the sum is unsigned. -/
def tinf_getbits_base : Proc :=
  proc ["d", "num", "base"] ["bits"] tinf_getbits_baseBody

def tinf_decode_symbolBody : Cmd :=
  "base" ::= BV.lit 32 0 ;;
  "offs" ::= BV.lit 32 0 ;;
  "len" ::= BV.lit 32 1 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    "bit" ::= CALL "tinf_getbits" [V "d", 1] ;;
    "offs" ::= BV.add 32 (BV.mul 32 2 (V "offs")) (V "bit") ;;
    WHEN (!? (BV.sle 32 (V "len") 15)) FAIL ;;
    IF (BV.slt 32 (V "offs") (BV.cast 16 (A "mem" (V "t" + 0 + (BV.cast 32 (V "len" + 2147483648) - 2147483648))))) (
      "go" ::= 0) (
      "base" ::= BV.add 32 (V "base") (BV.cast 16 (A "mem" (V "t" + 0 + (BV.cast 32 (V "len" + 2147483648) - 2147483648)))) ;;
      "offs" ::= BV.sub 32 (V "offs") (BV.cast 16 (A "mem" (V "t" + 0 + (BV.cast 32 (V "len" + 2147483648) - 2147483648)))) ;;
      "len" ::= BV.add 32 (V "len") 1)) ;;
  WHEN (!? (BV.sle 32 0 (BV.add 32 (V "base") (V "offs")) &&? BV.slt 32 (BV.add 32 (V "base") (V "offs")) 288)) (
    FAIL) ;;
  RETURN (BV.cast 16 (A "mem" (V "t" + 16 + (BV.cast 32 (BV.add 32 (V "base") (V "offs") + 2147483648) - 2147483648))))

/-- tinflate.c:226-260. -/
def tinf_decode_symbol : Proc :=
  proc ["d", "t"] ["base", "offs", "len", "go", "bit"] tinf_decode_symbolBody

def tinf_decode_treesBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "lengths" ::= CALL "arena_alloc" [320] ;;
  WHEN (V "lengths" <? 0) FAIL ;;
  "hlit" ::= CALL "tinf_getbits_base" [V "d", 5, 257] ;;
  "hdist" ::= CALL "tinf_getbits_base" [V "d", 5, 1] ;;
  "hclen" ::= CALL "tinf_getbits_base" [V "d", 4, 4] ;;
  WHEN (BV.ult 32 286 (V "hlit") ||? BV.ult 32 30 (V "hdist")) (
    G "heap_top" ::= V "mark" ;;
    RETURN (Expr.lit (-3))) ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "i") 19) (
    "mem"⟦V "lengths" + V "i"⟧ ::= BV.lit 8 0 ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "i" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "i") (V "hclen")) (
    "clen" ::= CALL "tinf_getbits" [V "d", 3] ;;
    "mem"⟦V "lengths" + BV.cast 8 (A "mem" (1 + V "i"))⟧ ::= BV.cast 8 (V "clen") ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  "res" ::= CALL "tinf_build_tree" [V "lt", V "lengths", 19] ;;
  WHEN (V "res" !=? 0) (
    G "heap_top" ::= V "mark" ;;
    RETURN (V "res")) ;;
  WHEN (BV.eq 32 (BV.cast 32 (A "mem" (V "lt" + 304))) (BV.lit 32 (-1))) (
    G "heap_top" ::= V "mark" ;;
    RETURN (Expr.lit (-3))) ;;
  "num" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "num") (BV.add 32 (V "hlit") (V "hdist"))) (
    "sym" ::= CALL "tinf_decode_symbol" [V "d", V "lt"] ;;
    WHEN (BV.slt 32 (BV.cast 32 (A "mem" (V "lt" + 304))) (V "sym")) (
      G "heap_top" ::= V "mark" ;;
      RETURN (Expr.lit (-3))) ;;
    IF (BV.eq 32 (V "sym") 16) (
      WHEN (BV.eq 32 (V "num") 0) (
        G "heap_top" ::= V "mark" ;;
        RETURN (Expr.lit (-3))) ;;
      "sym" ::= BV.cast 8 (A "mem" (V "lengths" + BV.sub 32 (V "num") 1)) ;;
      "length" ::= CALL "tinf_getbits_base" [V "d", 2, 3]) (
      IF (BV.eq 32 (V "sym") 17) (
        "sym" ::= BV.lit 32 0 ;;
        "length" ::= CALL "tinf_getbits_base" [V "d", 3, 3]) (
        IF (BV.eq 32 (V "sym") 18) (
          "sym" ::= BV.lit 32 0 ;;
          "length" ::= CALL "tinf_getbits_base" [V "d", 7, 11]) (
          "length" ::= BV.lit 32 1))) ;;
    WHEN (BV.ult 32 (BV.sub 32 (BV.add 32 (V "hlit") (V "hdist")) (V "num")) (V "length")) (
      G "heap_top" ::= V "mark" ;;
      RETURN (Expr.lit (-3))) ;;
    WHILE (!? (BV.eq 32 (V "length") 0)) (
      "length" ::= BV.sub 32 (V "length") 1 ;;
      "mem"⟦V "lengths" + V "num"⟧ ::= BV.cast 8 (V "sym") ;;
      "num" ::= BV.add 32 (V "num") 1) ;;
    "length" ::= BV.sub 32 (V "length") 1) ;;
  WHEN (BV.eq 32 (BV.cast 8 (A "mem" (V "lengths" + 256))) 0) (
    G "heap_top" ::= V "mark" ;;
    RETURN (Expr.lit (-3))) ;;
  "res" ::= CALL "tinf_build_tree" [V "lt", V "lengths", V "hlit"] ;;
  WHEN (V "res" !=? 0) (
    G "heap_top" ::= V "mark" ;;
    RETURN (V "res")) ;;
  "res" ::= CALL "tinf_build_tree" [V "dt", V "lengths" + V "hlit", V "hdist"] ;;
  WHEN (V "res" !=? 0) (
    G "heap_top" ::= V "mark" ;;
    RETURN (V "res")) ;;
  G "heap_top" ::= V "mark" ;;
  RETURN 0

/-- tinflate.c:263-385. -/
def tinf_decode_trees : Proc :=
  proc ["d", "lt", "dt"] ["mark", "lengths", "hlit", "hdist", "hclen", "i", "num", "length", "res", "clen", "sym"] tinf_decode_treesBody

def tinf_inflate_block_dataBody : Cmd :=
  WHILE BExpr.tt (
    "sym" ::= CALL "tinf_decode_symbol" [V "d", V "lt"] ;;
    WHEN (!? (BV.eq 32 (BV.cast 32 (A "mem" (V "d" + 4))) 0)) (RETURN (Expr.lit (-3))) ;;
    IF (BV.slt 32 (V "sym") 256) (
      WHEN (A "mem" (V "d" + 6) ==? A "mem" (V "d" + 7)) (RETURN (Expr.lit (-5))) ;;
      "mem"⟦A "mem" (V "d" + 6)⟧ ::= BV.cast 8 (V "sym") ;;
      "mem"⟦V "d" + 6⟧ ::= A "mem" (V "d" + 6) + 1) (
      WHEN (BV.eq 32 (V "sym") 256) (RETURN 0) ;;
      WHEN (BV.slt 32 (BV.cast 32 (A "mem" (V "lt" + 304))) (V "sym") ||? BV.slt 32 28 (BV.sub 32 (V "sym") 257) ||? BV.eq 32 (BV.cast 32 (A "mem" (V "dt" + 304))) (BV.lit 32 (-1))) (
        RETURN (Expr.lit (-3))) ;;
      "sym" ::= BV.sub 32 (V "sym") 257 ;;
      "length" ::= CALL "tinf_getbits_base" [V "d", BV.cast 8 (A "mem" (20 + (BV.cast 32 (V "sym" + 2147483648) - 2147483648))), BV.cast 16 (A "mem" (50 + (BV.cast 32 (V "sym" + 2147483648) - 2147483648)))] ;;
      "dist" ::= CALL "tinf_decode_symbol" [V "d", V "dt"] ;;
      WHEN (BV.slt 32 (BV.cast 32 (A "mem" (V "dt" + 304))) (V "dist") ||? BV.slt 32 29 (V "dist")) (
        RETURN (Expr.lit (-3))) ;;
      "offs" ::= CALL "tinf_getbits_base" [V "d", BV.cast 8 (A "mem" (80 + (BV.cast 32 (V "dist" + 2147483648) - 2147483648))), BV.cast 16 (A "mem" (110 + (BV.cast 32 (V "dist" + 2147483648) - 2147483648)))] ;;
      WHEN (A "mem" (V "d" + 6) - A "mem" (V "d" + 5) <? BV.cast 32 (V "offs" + 2147483648) - 2147483648) (
        RETURN (Expr.lit (-3))) ;;
      WHEN (A "mem" (V "d" + 7) - A "mem" (V "d" + 6) <? BV.cast 32 (V "length" + 2147483648) - 2147483648) (
        RETURN (Expr.lit (-5))) ;;
      "i" ::= BV.lit 32 0 ;;
      WHILE (BV.slt 32 (V "i") (V "length")) (
        "mem"⟦A "mem" (V "d" + 6) + (BV.cast 32 (V "i" + 2147483648) - 2147483648)⟧ ::= BV.cast 8 (A "mem" (A "mem" (V "d" + 6) + (BV.cast 32 (BV.sub 32 (V "i") (V "offs") + 2147483648) - 2147483648))) ;;
        "i" ::= BV.add 32 (V "i") 1) ;;
      "mem"⟦V "d" + 6⟧ ::= A "mem" (V "d" + 6) + (BV.cast 32 (V "length" + 2147483648) - 2147483648)))

/-- tinflate.c:390-480. -/
def tinf_inflate_block_data : Proc :=
  proc ["d", "lt", "dt"] ["sym", "length", "dist", "offs", "i"] tinf_inflate_block_dataBody

def tinf_inflate_uncompressed_blockBody : Cmd :=
  WHEN (A "mem" (V "d" + 1) - A "mem" (V "d" + 0) <? 4) (RETURN (Expr.lit (-3))) ;;
  "length" ::= CALL "read_le16" [A "mem" (V "d" + 0)] ;;
  "invlength" ::= CALL "read_le16" [A "mem" (V "d" + 0) + 2] ;;
  WHEN (!? (BV.eq 32 (V "length") (BV.band 32 (BV.compl 32 (V "invlength")) 65535))) (
    RETURN (Expr.lit (-3))) ;;
  "mem"⟦V "d" + 0⟧ ::= A "mem" (V "d" + 0) + 4 ;;
  WHEN (A "mem" (V "d" + 1) - A "mem" (V "d" + 0) <? V "length") (RETURN (Expr.lit (-3))) ;;
  WHEN (A "mem" (V "d" + 7) - A "mem" (V "d" + 6) <? V "length") (RETURN (Expr.lit (-5))) ;;
  WHILE (!? (BV.eq 32 (V "length") 0)) (
    "length" ::= BV.sub 32 (V "length") 1 ;;
    "mem"⟦A "mem" (V "d" + 6)⟧ ::= BV.cast 8 (A "mem" (A "mem" (V "d" + 0))) ;;
    "mem"⟦V "d" + 6⟧ ::= A "mem" (V "d" + 6) + 1 ;;
    "mem"⟦V "d" + 0⟧ ::= A "mem" (V "d" + 0) + 1) ;;
  "length" ::= BV.sub 32 (V "length") 1 ;;
  "mem"⟦V "d" + 2⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "d" + 3⟧ ::= BV.lit 32 0 ;;
  RETURN 0

/-- tinflate.c:483-522. The pointer differences are `long`; the `unsigned int` `length` converts to `long` without change, so the comparisons are on integers. -/
def tinf_inflate_uncompressed_block : Proc :=
  proc ["d"] ["length", "invlength"] tinf_inflate_uncompressed_blockBody

def tinf_inflate_fixed_blockBody : Cmd :=
  CALL "tinf_build_fixed_trees" [V "d" + 8, V "d" + 313] ;;
  "res" ::= CALL "tinf_inflate_block_data" [V "d", V "d" + 8, V "d" + 313] ;;
  RETURN (V "res")

/-- tinflate.c:525-532. -/
def tinf_inflate_fixed_block : Proc :=
  proc ["d"] ["res"] tinf_inflate_fixed_blockBody

def tinf_inflate_dynamic_blockBody : Cmd :=
  "res" ::= CALL "tinf_decode_trees" [V "d", V "d" + 8, V "d" + 313] ;;
  WHEN (V "res" !=? 0) (RETURN (V "res")) ;;
  "res" ::= CALL "tinf_inflate_block_data" [V "d", V "d" + 8, V "d" + 313] ;;
  RETURN (V "res")

/-- tinflate.c:535-546. -/
def tinf_inflate_dynamic_block : Proc :=
  proc ["d"] ["res"] tinf_inflate_dynamic_blockBody

def tinf_uncompressBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "d" ::= CALL "arena_alloc" [618] ;;
  WHEN (V "d" <? 0) FAIL ;;
  "mem"⟦V "d" + 0⟧ ::= V "source" ;;
  "mem"⟦V "d" + 1⟧ ::= A "mem" (V "d" + 0) + V "sourceLen" ;;
  "mem"⟦V "d" + 2⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "d" + 3⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "d" + 4⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "d" + 6⟧ ::= V "dest" ;;
  "mem"⟦V "d" + 5⟧ ::= A "mem" (V "d" + 6) ;;
  "mem"⟦V "d" + 7⟧ ::= A "mem" (V "d" + 6) + BV.cast 32 (A "mem" (V "destLen")) ;;
  "bfinal" ::= BV.lit 32 0 ;;
  WHILE (BV.eq 32 (V "bfinal") 0) (
    "bfinal" ::= CALL "tinf_getbits" [V "d", 1] ;;
    "btype" ::= CALL "tinf_getbits" [V "d", 2] ;;
    IF (BV.eq 32 (V "btype") 0) (
      "res" ::= CALL "tinf_inflate_uncompressed_block" [V "d"]) (
      IF (BV.eq 32 (V "btype") 1) (
        "res" ::= CALL "tinf_inflate_fixed_block" [V "d"]) (
        IF (BV.eq 32 (V "btype") 2) (
          "res" ::= CALL "tinf_inflate_dynamic_block" [V "d"]) (
          "res" ::= (Expr.lit (-3))))) ;;
    WHEN (V "res" !=? 0) (
      G "heap_top" ::= V "mark" ;;
      RETURN (V "res"))) ;;
  WHEN (!? (BV.eq 32 (BV.cast 32 (A "mem" (V "d" + 4))) 0)) (
    G "heap_top" ::= V "mark" ;;
    RETURN (Expr.lit (-3))) ;;
  "mem"⟦V "destLen"⟧ ::= BV.cast 32 (A "mem" (V "d" + 6) - A "mem" (V "d" + 5)) ;;
  G "heap_top" ::= V "mark" ;;
  RETURN 0

/-- tinflate.c:557-616. `d` is the address of the stack object holding the C local `struct tinf_data d`. -/
def tinf_uncompress : Proc :=
  proc ["dest", "destLen", "source", "sourceLen"] ["mark", "d", "bfinal", "btype", "res"] tinf_uncompressBody

def tinf_adler32Body : Cmd :=
  "buf" ::= V "data" ;;
  "s1" ::= BV.lit 32 1 ;;
  "s2" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 0 (V "length")) (
    IF (BV.ult 32 (V "length") 5552) (
      "k" ::= BV.cast 32 (V "length")) (
      "k" ::= BV.lit 32 5552) ;;
    "i" ::= BV.udiv 32 (V "k") 16 ;;
    WHILE (!? (BV.eq 32 (V "i") 0)) (
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 0))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 1))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 2))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 3))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 4))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 5))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 6))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 7))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 8))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 9))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 10))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 11))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 12))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 13))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 14))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      ("s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf" + 15))) ;;
       "s2" ::= BV.add 32 (V "s2") (V "s1")) ;;
      "i" ::= BV.sub 32 (V "i") 1 ;;
      "buf" ::= V "buf" + 16) ;;
    "i" ::= BV.urem 32 (V "k") 16 ;;
    WHILE (!? (BV.eq 32 (V "i") 0)) (
      "s1" ::= BV.add 32 (V "s1") (BV.cast 8 (A "mem" (V "buf"))) ;;
      "buf" ::= V "buf" + 1 ;;
      "s2" ::= BV.add 32 (V "s2") (V "s1") ;;
      "i" ::= BV.sub 32 (V "i") 1) ;;
    "s1" ::= BV.urem 32 (V "s1") 65521 ;;
    "s2" ::= BV.urem 32 (V "s2") 65521 ;;
    "length" ::= BV.sub 32 (V "length") (V "k")) ;;
  RETURN (BV.bor 32 (BV.shl 32 (V "s2") 16) (V "s1"))

/-- adler32.c:36-95. -/
def tinf_adler32 : Proc :=
  proc ["data", "length"] ["buf", "s1", "s2", "k", "i"] tinf_adler32Body

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  (("read_be32" : PName), read_be32),
  (("tinf_zlib_uncompress" : PName), tinf_zlib_uncompress),
  (("read_le16" : PName), read_le16),
  (("tinf_build_fixed_trees" : PName), tinf_build_fixed_trees),
  (("tinf_build_tree" : PName), tinf_build_tree),
  (("tinf_refill" : PName), tinf_refill),
  (("tinf_getbits_no_refill" : PName), tinf_getbits_no_refill),
  (("tinf_getbits" : PName), tinf_getbits),
  (("tinf_getbits_base" : PName), tinf_getbits_base),
  (("tinf_decode_symbol" : PName), tinf_decode_symbol),
  (("tinf_decode_trees" : PName), tinf_decode_trees),
  (("tinf_inflate_block_data" : PName), tinf_inflate_block_data),
  (("tinf_inflate_uncompressed_block" : PName), tinf_inflate_uncompressed_block),
  (("tinf_inflate_fixed_block" : PName), tinf_inflate_fixed_block),
  (("tinf_inflate_dynamic_block" : PName), tinf_inflate_dynamic_block),
  (("tinf_uncompress" : PName), tinf_uncompress),
  (("tinf_adler32" : PName), tinf_adler32),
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
def ints : List GVar := ["mem_cap", "heap_top", "tz_arena_base", "tz_source", "tz_source_len", "tz_dest", "tz_dest_cap", "tz_dest_len_ptr", "tz_res", "tz_dest_len"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

def zlibUncompressProgramMain : Cmd :=
  CALL "arena_reset" [G "tz_arena_base"] ;;
  "mem"⟦G "tz_dest_len_ptr"⟧ ::= BV.cast 32 (G "tz_dest_cap") ;;
  ("rv" ::= CALL "tinf_zlib_uncompress" [G "tz_dest", G "tz_dest_len_ptr", G "tz_source", BV.cast 32 (G "tz_source_len")] ;;
   G "tz_res" ::= V "rv") ;;
  G "tz_dest_len" ::= A "mem" (G "tz_dest_len_ptr")

def zlibUncompressProgram : Program where
  ints := ints
  arrays := arrays
  procs := ("main", proc [] ["rv"] zlibUncompressProgramMain) :: procs
  main := "main"

end LHL.Bench.Clib.Tinf
