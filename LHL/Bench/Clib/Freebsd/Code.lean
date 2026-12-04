/-
  SPDX-License-Identifier: BSD-2-Clause AND BSD-3-Clause AND ISC AND MIT AND Apache-2.0 WITH LLVM-exception

  FreeBSD (16.0-CURRENT).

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

namespace LHL.Bench.Clib.Freebsd

def strcspnBody : Cmd :=
  WHEN (BV.eq 8 (A "mem" (V "s")) 0) (RETURN 0) ;;
  "mem"⟦V "tbl"⟧ ::= 1 ;;
  "mem"⟦V "tbl" + 1⟧ ::= 0 ;;
  "mem"⟦V "tbl" + 2⟧ ::= 0 ;;
  "mem"⟦V "tbl" + 3⟧ ::= 0 ;;
  WHILE (!? (BV.eq 8 (A "mem" (V "charset")) 0)) (
    "idx" ::= BV.udiv 32 (BV.cast 8 (A "mem" (V "charset"))) 64 ;;
    "bit" ::= BV.shl 64 (BV.lit 64 1) (BV.urem 32 (BV.cast 8 (A "mem" (V "charset"))) 64) ;;
    "mem"⟦V "tbl" + V "idx"⟧ ::= BV.bor 64 (A "mem" (V "tbl" + V "idx")) (V "bit") ;;
    "charset" ::= V "charset" + 1) ;;
  "s1" ::= V "s" ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0) (
    "idx" ::= BV.udiv 32 (BV.cast 8 (A "mem" (V "s1"))) 64 ;;
    "bit" ::= BV.shl 64 (BV.lit 64 1) (BV.urem 32 (BV.cast 8 (A "mem" (V "s1"))) 64) ;;
    IF (!? (BV.eq 64 (BV.band 64 (A "mem" (V "tbl" + V "idx")) (V "bit")) 0)) (
      "go" ::= 0) (
      "s1" ::= V "s1" + 1)) ;;
  RETURN (V "s1" - V "s")

/-- strcspn.c:36-71. The length of the initial segment of the string `s` made of bytes that do not occur in the string `charset`; `tbl` is the four-cell bitmap the C keeps on its stack. -/
def strcspn : Proc :=
  proc ["s", "charset", "tbl"] ["s1", "bit", "idx", "go"] strcspnBody

def «__timingsafe_memcmpBody» : Cmd :=
  "p1" ::= V "b1" ;;
  "p2" ::= V "b2" ;;
  "res" ::= 0 ;;
  "done" ::= 0 ;;
  "i" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "i") (V "len")) (
    "lt" ::= BV.ashr 32 (BV.sub 32 (A "mem" (V "p1" + V "i")) (A "mem" (V "p2" + V "i"))) 8 ;;
    "gt" ::= BV.ashr 32 (BV.sub 32 (A "mem" (V "p2" + V "i")) (A "mem" (V "p1" + V "i"))) 8 ;;
    "cmp" ::= BV.sub 32 (V "lt") (V "gt") ;;
    "res" ::= BV.bor 32 (V "res") (BV.band 32 (V "cmp") (BV.compl 32 (V "done"))) ;;
    "done" ::= BV.bor 32 (V "done") (BV.bor 32 (V "lt") (V "gt")) ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  RETURN (V "res")

/-- timingsafe_memcmp.c:23-48. The sign (-1, 0 or 1, as an `int`) of the first difference between the `len` bytes at `b1` and at `b2`, in time that does not depend on where it is. -/
def «__timingsafe_memcmp» : Proc :=
  proc ["b1", "b2", "len"] ["p1", "p2", "i", "res", "done", "lt", "gt", "cmp"] «__timingsafe_memcmpBody»

def threebyte_memmemBody : Cmd :=
  "nw" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (A "mem" (V "n")) 24) (BV.shl 32 (A "mem" (V "n" + 1)) 16)) (BV.shl 32 (A "mem" (V "n" + 2)) 8) ;;
  "hw" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (A "mem" (V "h")) 24) (BV.shl 32 (A "mem" (V "h" + 1)) 16)) (BV.shl 32 (A "mem" (V "h" + 2)) 8) ;;
  "h" ::= V "h" + 3 ;;
  "k" ::= BV.sub 64 (V "k") 3 ;;
  WHILE (!? (BV.eq 64 (V "k") 0)) (
    WHEN (BV.eq 32 (V "hw") (V "nw")) (RETURN (V "h" - 3)) ;;
    "k" ::= BV.sub 64 (V "k") 1 ;;
    "hw" ::= BV.shl 32 (BV.bor 32 (V "hw") (A "mem" (V "h"))) 8 ;;
    "h" ::= V "h" + 1) ;;
  IF (BV.eq 32 (V "hw") (V "nw")) (RETURN (V "h" - 3)) (RETURN 0)

/-- memmem.c:38-47. The first occurrence of the three bytes at `n` among the `k` bytes at `h` (`k ≥ 3`, which `memmem` ensures): its address, or null. -/
def threebyte_memmem : Proc :=
  proc ["h", "k", "n"] ["nw", "hw"] threebyte_memmemBody

def gcdBody : Cmd :=
  "c" ::= V "a" % V "b" ;;
  WHILE (V "c" !=? 0) (
    "a" ::= V "b" ;;
    "b" ::= V "c" ;;
    "c" ::= V "a" % V "b") ;;
  RETURN (V "b")

/-- getopt_long.c:126-139. The greatest common divisor of `a` and `b`, by Euclid's algorithm. -/
def gcd : Proc :=
  proc ["a", "b"] ["c"] gcdBody

def permute_argsBody : Cmd :=
  "nnonopts" ::= V "panonopt_end" - V "panonopt_start" ;;
  "nopts" ::= V "opt_end" - V "panonopt_end" ;;
  "ncycle" ::= CALL "gcd" [V "nnonopts", V "nopts"] ;;
  "cyclelen" ::= (V "opt_end" - V "panonopt_start") / V "ncycle" ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "ncycle") (
    "cstart" ::= V "panonopt_end" + V "i" ;;
    "pos" ::= V "cstart" ;;
    "j" ::= 0 ;;
    WHILE (V "j" <? V "cyclelen") (
      IF (V "panonopt_end" <=? V "pos") (
        "pos" ::= V "pos" - V "nnonopts") (
        "pos" ::= V "pos" + V "nopts") ;;
      "swap" ::= A "mem" (V "nargv" + V "pos") ;;
      "mem"⟦V "nargv" + V "pos"⟧ ::= A "mem" (V "nargv" + V "cstart") ;;
      "mem"⟦V "nargv" + V "cstart"⟧ ::= V "swap" ;;
      "j" ::= V "j" + 1) ;;
    "i" ::= V "i" + 1)

/-- getopt_long.c:146-176. Exchanges the block `nargv[panonopt_start .. panonopt_end)` with the block `nargv[panonopt_end .. opt_end)`, each keeping its order, in place: `gcd` cycles of the rotation, each walked from its leader. -/
def permute_args : Proc :=
  proc ["panonopt_start", "panonopt_end", "opt_end", "nargv"] ["cstart", "cyclelen", "i", "j", "ncycle", "nnonopts", "nopts", "pos", "swap"] permute_argsBody

def isspaceBody : Cmd :=
  IF (V "c" ==? 32 ||? V "c" >=? 9 &&? V "c" <=? 13) (RETURN 1) (RETURN 0)

/-- ctype.h:42-46. White space: `' '` or `'\t'` to `'\r'`. -/
def isspace : Proc :=
  proc ["c"] [] isspaceBody

def isasciiBody : Cmd :=
  IF (BV.eq 32 (BV.band 32 (V "c") (BV.compl 32 127)) 0) (RETURN 1) (RETURN 0)

/-- ctype.h:48-52. `(c & ~0x7f) == 0`. -/
def isascii : Proc :=
  proc ["c"] [] isasciiBody

def isupperBody : Cmd :=
  IF (V "c" >=? 65 &&? V "c" <=? 90) (RETURN 1) (RETURN 0)

/-- ctype.h:54-58. `'A'` to `'Z'`. -/
def isupper : Proc :=
  proc ["c"] [] isupperBody

def islowerBody : Cmd :=
  IF (V "c" >=? 97 &&? V "c" <=? 122) (RETURN 1) (RETURN 0)

/-- ctype.h:60-64. `'a'` to `'z'`. -/
def islower : Proc :=
  proc ["c"] [] islowerBody

def isalphaBody : Cmd :=
  "u" ::= CALL "isupper" [V "c"] ;;
  WHEN (V "u" !=? 0) (RETURN 1) ;;
  "l" ::= CALL "islower" [V "c"] ;;
  IF (V "l" !=? 0) (RETURN 1) (RETURN 0)

/-- ctype.h:66-70. `isupper(c) || islower(c)`. -/
def isalpha : Proc :=
  proc ["c"] ["u", "l"] isalphaBody

def isdigitBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (RETURN 1) (RETURN 0)

/-- ctype.h:72-76. `'0'` to `'9'`. -/
def isdigit : Proc :=
  proc ["c"] [] isdigitBody

def strtoulBody : Cmd :=
  "s" ::= V "nptr" ;;
  "neg" ::= 0 ;;
  ("c" ::= BV.cast 8 (A "mem" (V "s")) ;;
   "s" ::= V "s" + 1) ;;
  "t" ::= CALL "isspace" [V "c"] ;;
  WHILE (V "t" !=? 0) (
    ("c" ::= BV.cast 8 (A "mem" (V "s")) ;;
     "s" ::= V "s" + 1) ;;
    "t" ::= CALL "isspace" [V "c"]) ;;
  IF (V "c" ==? 45) (
    "neg" ::= 1 ;;
    "c" ::= BV.cast 8 (A "mem" (V "s")) ;;
    "s" ::= V "s" + 1) (
    WHEN (V "c" ==? 43) (
      "c" ::= BV.cast 8 (A "mem" (V "s")) ;;
      "s" ::= V "s" + 1)) ;;
  WHEN ((V "base" ==? 0 ||? V "base" ==? 16) &&? V "c" ==? 48 &&? (BV.eq 8 (A "mem" (V "s")) 120 ||? BV.eq 8 (A "mem" (V "s")) 88)) (
    "c" ::= BV.cast 8 (A "mem" (V "s" + 1)) ;;
    "s" ::= V "s" + 2 ;;
    "base" ::= 16) ;;
  WHEN (V "base" ==? 0) (IF (V "c" ==? 48) ("base" ::= 8) ("base" ::= 10)) ;;
  "cutoff" ::= BV.udiv 64 (BV.lit 64 (-1)) (V "base") ;;
  "cutlim" ::= BV.urem 64 (BV.lit 64 (-1)) (V "base") ;;
  "acc" ::= BV.lit 64 0 ;;
  "any" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0) (
    "t" ::= CALL "isascii" [V "c"] ;;
    IF (V "t" ==? 0) (
      "go" ::= 0) (
      "t" ::= CALL "isdigit" [V "c"] ;;
      IF (V "t" !=? 0) (
        "c" ::= BV.cast 8 (BV.sub 32 (V "c") 48)) (
        "t" ::= CALL "isalpha" [V "c"] ;;
        IF (V "t" !=? 0) (
          "t" ::= CALL "isupper" [V "c"] ;;
          IF (V "t" !=? 0) (
            "c" ::= BV.cast 8 (BV.sub 32 (V "c") 55)) (
            "c" ::= BV.cast 8 (BV.sub 32 (V "c") 87))) (
          "go" ::= 0)) ;;
      WHEN (V "go" !=? 0) (
        IF (V "base" <=? V "c") (
          "go" ::= 0) (
          IF (V "any" <? 0 ||? BV.ult 64 (V "cutoff") (V "acc") ||? BV.eq 64 (V "acc") (V "cutoff") &&? V "cutlim" <? V "c") (
            "any" ::= -1) (
            "any" ::= 1 ;;
            "acc" ::= BV.mul 64 (V "acc") (V "base") ;;
            "acc" ::= BV.add 64 (V "acc") (V "c")) ;;
          "c" ::= BV.cast 8 (A "mem" (V "s")) ;;
          "s" ::= V "s" + 1)))) ;;
  IF (V "any" <? 0) (
    "acc" ::= BV.lit 64 (-1)) (
    WHEN (V "neg" !=? 0) ("acc" ::= BV.neg 64 (V "acc"))) ;;
  WHEN (V "endptr" !=? 0) (
    IF (V "any" !=? 0) ("mem"⟦V "endptr"⟧ ::= V "s" - 1) ("mem"⟦V "endptr"⟧ ::= V "nptr")) ;;
  RETURN (V "acc")

/-- strtoul.c:46-102. The `unsigned long` that the string at `nptr` spells in `base` (0 for C's prefix rules): leading white space, an optional sign, an optional `0x` prefix, the longest run of digits; `ULONG_MAX` on overflow, the negation modulo 2^64 after a `-`. `*endptr`, unless `endptr` is null, receives the address after the digits, or `nptr` when there are none. -/
def strtoul : Proc :=
  proc ["nptr", "endptr", "base"] ["s", "acc", "c", "cutoff", "neg", "any", "cutlim", "t", "go"] strtoulBody

def mulmodBody : Cmd :=
  "x" ::= BV.lit 64 0 ;;
  "an" ::= BV.urem 64 (V "a") (V "n") ;;
  WHILE (!? (BV.eq 64 (V "b") 0)) (
    WHEN (!? (BV.eq 64 (BV.band 64 (V "b") 1) 0)) (
      "x" ::= BV.add 64 (V "x") (V "an") ;;
      WHEN (BV.ult 64 (V "x") (V "an") ||? !? (BV.ult 64 (V "x") (V "n"))) (
        "x" ::= BV.sub 64 (V "x") (V "n"))) ;;
    IF (BV.ult 64 (BV.add 64 (V "an") (V "an")) (V "an")) (
      "an" ::= BV.sub 64 (BV.add 64 (V "an") (V "an")) (V "n")) (
      IF (!? (BV.ult 64 (BV.add 64 (V "an") (V "an")) (V "n"))) (
        "an" ::= BV.sub 64 (BV.add 64 (V "an") (V "an")) (V "n")) (
        "an" ::= BV.add 64 (V "an") (V "an"))) ;;
    "b" ::= BV.lshr 64 (V "b") 1) ;;
  RETURN (V "x")

/-- spsp.c:33-55. `a * b % n` for `0 < n`, by doubling and adding modulo `n` without overflowing 64 bits. -/
def mulmod : Proc :=
  proc ["a", "b", "n"] ["x", "an"] mulmodBody

def powmodBody : Cmd :=
  "x" ::= BV.lit 64 1 ;;
  WHILE (!? (BV.eq 64 (V "r") 0)) (
    WHEN (!? (BV.eq 64 (BV.band 64 (V "r") 1) 0)) (
      "x" ::= CALL "mulmod" [V "a", V "x", V "n"]) ;;
    "a" ::= CALL "mulmod" [V "a", V "a", V "n"] ;;
    "r" ::= BV.lshr 64 (V "r") 1) ;;
  RETURN (V "x")

/-- spsp.c:58-71. `a^r % n` for `0 < n`, by squaring and multiplying with `mulmod`; 1 when `r = 0`, even for `n = 1`. -/
def powmod : Proc :=
  proc ["a", "r", "n"] ["x"] powmodBody

def ffslBody : Cmd :=
  WHEN (BV.eq 64 (V "mask") 0) (RETURN 0) ;;
  "bit" ::= 1 ;;
  WHILE (BV.eq 64 (BV.band 64 (V "mask") 1) 0) (
    "mask" ::= BV.lshr 64 (V "mask") 1 ;;
    "bit" ::= V "bit" + 1) ;;
  RETURN (V "bit")

/-- ffs.c:37-47. `ffsl(mask)`: the position, from 1, of the least significant set bit of the 64-bit `mask`, or 0 when no bit is set; libkern's `ffs` at the width of `long`. -/
def ffsl : Proc :=
  proc ["mask"] ["bit"] ffslBody

def bit_ntestBody : Cmd :=
  IF (V "match" ==? 0) ("mask" ::= 0) ("mask" ::= BV.lit 64 (-1)) ;;
  "stopbitstr" ::= V "bitstr" + V "stop" / 64 ;;
  "bitstr" ::= V "bitstr" + V "start" / 64 ;;
  WHEN (V "bitstr" ==? V "stopbitstr") (
    IF (BV.eq 64 (BV.band 64 (BV.xor 64 (A "mem" (V "bitstr")) (V "mask")) (BV.band 64 (BV.shl 64 (BV.lit 64 (-1)) (BV.urem 64 (V "start") 64)) (BV.lshr 64 (BV.lit 64 (-1)) (BV.sub 64 (BV.sub 64 64 (BV.urem 64 (V "stop") 64)) 1)))) 0) (
      RETURN 1) (
      RETURN 0)) ;;
  WHEN (!? (BV.eq 64 (BV.urem 64 (V "start") 64) 0)) (
    "w" ::= A "mem" (V "bitstr") ;;
    "bitstr" ::= V "bitstr" + 1 ;;
    WHEN (!? (BV.eq 64 (BV.band 64 (BV.xor 64 (V "w") (V "mask")) (BV.band 64 (BV.shl 64 (BV.lit 64 (-1)) (BV.urem 64 (V "start") 64)) (BV.lshr 64 (BV.lit 64 (-1)) (BV.sub 64 (BV.sub 64 64 (BV.urem 64 63 64)) 1)))) 0)) (
      RETURN 0)) ;;
  WHEN (BV.eq 64 (BV.urem 64 (V "stop") 64) 63) ("stopbitstr" ::= V "stopbitstr" + 1) ;;
  WHILE (V "bitstr" <? V "stopbitstr") (
    "w" ::= A "mem" (V "bitstr") ;;
    "bitstr" ::= V "bitstr" + 1 ;;
    WHEN (!? (BV.eq 64 (V "w") (V "mask"))) (RETURN 0)) ;;
  IF (BV.eq 64 (BV.urem 64 (V "stop") 64) 63 ||? BV.eq 64 (BV.band 64 (BV.xor 64 (A "mem" (V "stopbitstr")) (V "mask")) (BV.band 64 (BV.shl 64 (BV.lit 64 (-1)) (BV.urem 64 0 64)) (BV.lshr 64 (BV.lit 64 (-1)) (BV.sub 64 (BV.sub 64 64 (BV.urem 64 (V "stop") 64)) 1)))) 0) (
    RETURN 1) (
    RETURN 0)

/-- bitstring.h:155-180. Whether the bits `start` to `stop` (inclusive) of the bit string at `bitstr` are all `match` (0: all clear; otherwise all set): 1 or 0. -/
def bit_ntest : Proc :=
  proc ["bitstr", "start", "stop", "match"] ["stopbitstr", "mask", "w"] bit_ntestBody

def bit_ff_area_at_Body : Cmd :=
  WHEN (V "nbits" <? V "start" + V "size" ||? V "nbits" ==? 0) (RETURN (-1)) ;;
  IF (V "match" !=? 0) ("mask" ::= BV.lit 64 (-1)) ("mask" ::= 0) ;;
  IF ((V "size" - 1) / 64 ==? 0) ("maxshft" ::= V "size") ("maxshft" ::= 64) ;;
  "value" ::= V "start" ;;
  "curbitstr" ::= V "bitstr" + V "start" / 64 ;;
  "test" ::= BV.compl 64 (BV.shl 64 (BV.lit 64 (-1)) (BV.urem 64 (V "start") 64)) ;;
  "last" ::= V "size" - 1 ;;
  "test" ::= BV.bor 64 (V "test") (BV.xor 64 (V "mask") (A "mem" (V "curbitstr"))) ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0 &&? !? (V "last" / 64 ==? 0 &&? BV.eq 64 (BV.band 64 (V "test") (BV.band 64 (BV.shl 64 (BV.lit 64 (-1)) (BV.urem 64 0 64)) (BV.lshr 64 (BV.lit 64 (-1)) (BV.sub 64 (BV.sub 64 64 (BV.urem 64 (V "last") 64)) 1)))) 0)) (
    WHEN (!? (BV.eq 64 (V "test") 0)) (
      "shft" ::= V "maxshft" ;;
      WHILE (V "shft" >? 1 &&? !? (BV.eq 64 (BV.band 64 (V "test") (BV.add 64 (V "test") 1)) 0)) (
        "test" ::= BV.bor 64 (V "test") (BV.lshr 64 (V "test") (V "shft" / 2)) ;;
        "shft" ::= (V "shft" + 1) / 2) ;;
      "t" ::= CALL "ffsl" [BV.compl 64 (BV.lshr 64 (V "test") 1)] ;;
      "last" ::= V "t" ;;
      "value" ::= (V "curbitstr" - V "bitstr") * 64 + V "last" ;;
      IF (V "nbits" <? V "value" + V "size") (
        "value" ::= -1 ;;
        "go" ::= 0) (
        "last" ::= V "last" + V "size" - 1 ;;
        WHEN (V "last" / 64 ==? 0) ("go" ::= 0))) ;;
    WHEN (V "go" !=? 0) (
      "last" ::= V "last" - 64 ;;
      "curbitstr" ::= V "curbitstr" + 1 ;;
      "test" ::= BV.xor 64 (V "mask") (A "mem" (V "curbitstr")))) ;;
  RETURN (V "value")

/-- bitstring.h:277-318. The first position at or after `start` where `size` consecutive bits, all `match` (0: clear; otherwise set), begin and end below `nbits`; -1 when there is none. -/
def bit_ff_area_at_ : Proc :=
  proc ["bitstr", "start", "nbits", "size", "match"] ["curbitstr", "mask", "test", "last", "shft", "maxshft", "value", "go", "t"] bit_ff_area_at_Body

def «__clzsi2Body» : Cmd :=
  "x" ::= BV.cast 32 (V "a") ;;
  IF (BV.eq 32 (BV.band 32 (V "x") 4294901760) 0) ("t" ::= 16) ("t" ::= 0) ;;
  "x" ::= BV.lshr 32 (V "x") (BV.sub 32 16 (V "t")) ;;
  "r" ::= V "t" ;;
  (IF (BV.eq 32 (BV.band 32 (V "x") 65280) 0) ("t" ::= 8) ("t" ::= 0) ;;
   "x" ::= BV.lshr 32 (V "x") (BV.sub 32 8 (V "t")) ;;
   "r" ::= BV.add 32 (V "r") (V "t")) ;;
  (IF (BV.eq 32 (BV.band 32 (V "x") 240) 0) ("t" ::= 4) ("t" ::= 0) ;;
   "x" ::= BV.lshr 32 (V "x") (BV.sub 32 4 (V "t")) ;;
   "r" ::= BV.add 32 (V "r") (V "t")) ;;
  (IF (BV.eq 32 (BV.band 32 (V "x") 12) 0) ("t" ::= 2) ("t" ::= 0) ;;
   "x" ::= BV.lshr 32 (V "x") (BV.sub 32 2 (V "t")) ;;
   "r" ::= BV.add 32 (V "r") (V "t")) ;;
  IF (BV.eq 32 (BV.band 32 (V "x") 2) 0) ("m" ::= BV.lit 32 (-1)) ("m" ::= 0) ;;
  RETURN (BV.add 32 (V "r") (BV.band 32 (BV.sub 32 2 (V "x")) (V "m")))

/-- clzsi2.c:18-48. The number of leading zero bits of the 32-bit `a` (32 for 0, which the C's comment excludes and its code computes). -/
def «__clzsi2» : Proc :=
  proc ["a"] ["x", "t", "r", "m"] «__clzsi2Body»

def «__udivsi3Body» : Cmd :=
  IF (!? (BV.eq 32 (V "d") 0)) ("cd" ::= CALL "__clzsi2" [V "d"]) ("cd" ::= 32) ;;
  IF (!? (BV.eq 32 (V "n") 0)) ("cn" ::= CALL "__clzsi2" [V "n"]) ("cn" ::= 32) ;;
  "sr" ::= BV.sub 32 (V "cd") (V "cn") ;;
  WHEN (BV.ult 32 31 (V "sr")) (RETURN 0) ;;
  WHEN (BV.eq 32 (V "sr") 31) (RETURN (V "n")) ;;
  "sr" ::= BV.add 32 (V "sr") 1 ;;
  "r" ::= BV.lshr 32 (V "n") (V "sr") ;;
  "n" ::= BV.shl 32 (V "n") (BV.sub 32 32 (V "sr")) ;;
  "carry" ::= 0 ;;
  WHILE (BV.ult 32 0 (V "sr")) (
    "r" ::= BV.bor 32 (BV.shl 32 (V "r") 1) (BV.lshr 32 (V "n") 31) ;;
    "n" ::= BV.bor 32 (BV.shl 32 (V "n") 1) (V "carry") ;;
    "s" ::= BV.ashr 32 (BV.sub 32 (BV.sub 32 (V "d") (V "r")) 1) 31 ;;
    "carry" ::= BV.band 32 (V "s") 1 ;;
    "r" ::= BV.sub 32 (V "r") (BV.band 32 (V "d") (V "s")) ;;
    "sr" ::= BV.sub 32 (V "sr") 1) ;;
  "n" ::= BV.bor 32 (BV.shl 32 (V "n") 1) (V "carry") ;;
  RETURN (V "n")

/-- udivsi3.c:21-23. `__udivsi3(n, d)`: `n / d` on `su_int`, for `d ≠ 0` (C leaves `d = 0` unspecified), by restoring shift-and-subtract division without branches (`__udivXi3`, int_div_impl.inc:15-42). -/
def «__udivsi3» : Proc :=
  proc ["n", "d"] ["cd", "cn", "sr", "r", "carry", "s"] «__udivsi3Body»

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  (("strcspn" : PName), strcspn),
  (("__timingsafe_memcmp" : PName), «__timingsafe_memcmp»),
  (("threebyte_memmem" : PName), threebyte_memmem),
  (("gcd" : PName), gcd),
  (("permute_args" : PName), permute_args),
  (("isspace" : PName), isspace),
  (("isascii" : PName), isascii),
  (("isupper" : PName), isupper),
  (("islower" : PName), islower),
  (("isalpha" : PName), isalpha),
  (("isdigit" : PName), isdigit),
  (("strtoul" : PName), strtoul),
  (("mulmod" : PName), mulmod),
  (("powmod" : PName), powmod),
  (("ffsl" : PName), ffsl),
  (("bit_ntest" : PName), bit_ntest),
  (("bit_ff_area_at_" : PName), bit_ff_area_at_),
  (("__clzsi2" : PName), «__clzsi2»),
  (("__udivsi3" : PName), «__udivsi3»)]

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

end LHL.Bench.Clib.Freebsd
