/-
  SPDX-License-Identifier: ISC

  libsodium (60b751c): hexadecimal and Base64 codecs.

  The transcribed C functions as LHL procedures, and the drivers of the
  library's claim as LHL programs.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  LP64 (`size_t` 64 bits, `int` 32 bits, `char` signed 8 bits), assertions
  enabled (a failed `assert` is a fault), `sodium_misuse()` a fault.  A
  pointer is a cell offset into `mem`, cell zero is null, one byte is one
  cell holding `0..255`; a pointer stored in memory is the offset itself.
-/
import LHL.Core
import LHL.Notation
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Sodium

def b64_byte_to_charBody : Cmd :=
  RETURN (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.band 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) (BV.add 32 (V "x") 65)) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255)) (BV.add 32 (V "x") 71))) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 62) 8) 255)) (BV.add 32 (V "x") (Expr.lit (-4))))) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 62)) 8) 255) 255) 43)) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 63)) 8) 255) 255) 47))

/-- codecs.c:117-124. -/
def b64_byte_to_char : Proc :=
  proc ["x"] [] b64_byte_to_charBody

def b64_char_to_byteBody : Cmd :=
  "c" ::= BV.cast 8 (V "c_") ;;
  "x" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 65) 8) 255) 255) (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 90 (V "c")) 8) 255) 255)) (BV.sub 32 (V "c") 65)) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 97) 8) 255) 255) (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 122 (V "c")) 8) 255) 255)) (BV.sub 32 (V "c") 71))) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 48) 8) 255) 255) (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 57 (V "c")) 8) 255) 255)) (BV.sub 32 (V "c") (Expr.lit (-4))))) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "c") 43)) 8) 255) 255) 62)) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "c") 47)) 8) 255) 255) 63) ;;
  RETURN (BV.bor 32 (V "x") (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 0)) 8) 255) 255) (BV.xor 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "c") 65)) 8) 255) 255) 255)))

/-- codecs.c:126-137. -/
def b64_char_to_byte : Proc :=
  proc ["c_"] ["c", "x"] b64_char_to_byteBody

def b64_byte_to_urlsafe_charBody : Cmd :=
  RETURN (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.band 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) (BV.add 32 (V "x") 65)) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255)) (BV.add 32 (V "x") 71))) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 62) 8) 255)) (BV.add 32 (V "x") (Expr.lit (-4))))) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 62)) 8) 255) 255) 45)) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 63)) 8) 255) 255) 95))

/-- codecs.c:139-146. -/
def b64_byte_to_urlsafe_char : Proc :=
  proc ["x"] [] b64_byte_to_urlsafe_charBody

def b64_urlsafe_char_to_byteBody : Cmd :=
  "c" ::= BV.cast 8 (V "c_") ;;
  "x" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 65) 8) 255) 255) (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 90 (V "c")) 8) 255) 255)) (BV.sub 32 (V "c") 65)) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 97) 8) 255) 255) (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 122 (V "c")) 8) 255) 255)) (BV.sub 32 (V "c") 71))) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 48) 8) 255) 255) (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 57 (V "c")) 8) 255) 255)) (BV.sub 32 (V "c") (Expr.lit (-4))))) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "c") 45)) 8) 255) 255) 62)) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "c") 95)) 8) 255) 255) 63) ;;
  RETURN (BV.bor 32 (V "x") (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 0)) 8) 255) 255) (BV.xor 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "c") 65)) 8) 255) 255) 255)))

/-- codecs.c:148-159. -/
def b64_urlsafe_char_to_byte : Proc :=
  proc ["c_"] ["c", "x"] b64_urlsafe_char_to_byteBody

def sodium_base64_check_variantBody : Cmd :=
  WHEN (!? (BV.eq 32 (BV.band 32 (V "variant") (BV.compl 32 6)) 1)) FAIL

/-- codecs.c:165-171. -/
def sodium_base64_check_variant : Proc :=
  proc ["variant"] [] sodium_base64_check_variantBody

def sodium_base64_encoded_lenBody : Cmd :=
  CALL "sodium_base64_check_variant" [V "variant"] ;;
  WHEN (BV.ult 64 (BV.udiv 64 (BV.sub 64 18446744073709551615 5) 4) (BV.udiv 64 (V "bin_len") 3)) (
    FAIL) ;;
  IF (BV.ult 64 (BV.udiv 64 (BV.sub 64 18446744073709551615 5) 4) (BV.udiv 64 (V "bin_len") 3)) (
    RETURN 18446744073709551615) (
    RETURN (BV.add 64 (BV.add 64 (BV.mul 64 (BV.udiv 64 (V "bin_len") 3) 4) (BV.mul 64 (BV.band 64 (BV.bor 64 (BV.sub 64 (V "bin_len") (BV.mul 64 (BV.udiv 64 (V "bin_len") 3) 3)) (BV.lshr 64 (BV.sub 64 (V "bin_len") (BV.mul 64 (BV.udiv 64 (V "bin_len") 3) 3)) 1)) 1) (BV.sub 64 4 (BV.band 64 (BV.sub 32 0 (BV.lshr 32 (BV.band 32 (V "variant") 2) 1)) (BV.sub 64 3 (BV.sub 64 (V "bin_len") (BV.mul 64 (BV.udiv 64 (V "bin_len") 3) 3))))))) 1))

/-- codecs.c:173-182, with the macro of utils.h:79-88. -/
def sodium_base64_encoded_len : Proc :=
  proc ["bin_len", "variant"] [] sodium_base64_encoded_lenBody

def sodium_bin2base64Body : Cmd :=
  "acc_len" ::= BV.lit 64 0 ;;
  "b64_pos" ::= BV.lit 64 0 ;;
  "bin_pos" ::= BV.lit 64 0 ;;
  "acc" ::= BV.lit 32 0 ;;
  CALL "sodium_base64_check_variant" [V "variant"] ;;
  "nibbles" ::= BV.udiv 64 (V "bin_len") 3 ;;
  WHEN (BV.ult 64 (BV.udiv 64 (BV.sub 64 18446744073709551615 5) 4) (V "nibbles")) FAIL ;;
  "remainder" ::= BV.sub 64 (V "bin_len") (BV.mul 64 3 (V "nibbles")) ;;
  "b64_len" ::= BV.mul 64 (V "nibbles") 4 ;;
  WHEN (!? (BV.eq 64 (V "remainder") 0)) (
    IF (BV.eq 32 (BV.band 32 (V "variant") 2) 0) (
      "b64_len" ::= BV.add 64 (V "b64_len") 4) (
      "b64_len" ::= BV.add 64 (V "b64_len") (BV.add 64 2 (BV.lshr 64 (V "remainder") 1)))) ;;
  WHEN (BV.ule 64 (V "b64_maxlen") (V "b64_len")) FAIL ;;
  IF (!? (BV.eq 32 (BV.band 32 (V "variant") 4) 0)) (
    WHILE (BV.ult 64 (V "bin_pos") (V "bin_len")) (
      "acc" ::= BV.add 32 (BV.shl 32 (V "acc") 8) (BV.cast 8 (A "mem" (V "bin" + V "bin_pos"))) ;;
      "bin_pos" ::= BV.add 64 (V "bin_pos") 1 ;;
      "acc_len" ::= BV.add 64 (V "acc_len") 8 ;;
      WHILE (BV.ule 64 6 (V "acc_len")) (
        "acc_len" ::= BV.sub 64 (V "acc_len") 6 ;;
        "ch" ::= CALL "b64_byte_to_urlsafe_char" [BV.band 32 (BV.lshr 32 (V "acc") (V "acc_len")) 63] ;;
        "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.cast 8 (V "ch") ;;
        "b64_pos" ::= BV.add 64 (V "b64_pos") 1)) ;;
    WHEN (BV.ult 64 0 (V "acc_len")) (
      "ch" ::= CALL "b64_byte_to_urlsafe_char" [BV.band 32 (BV.shl 32 (V "acc") (BV.sub 64 6 (V "acc_len"))) 63] ;;
      "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.cast 8 (V "ch") ;;
      "b64_pos" ::= BV.add 64 (V "b64_pos") 1)) (
    WHILE (BV.ult 64 (V "bin_pos") (V "bin_len")) (
      "acc" ::= BV.add 32 (BV.shl 32 (V "acc") 8) (BV.cast 8 (A "mem" (V "bin" + V "bin_pos"))) ;;
      "bin_pos" ::= BV.add 64 (V "bin_pos") 1 ;;
      "acc_len" ::= BV.add 64 (V "acc_len") 8 ;;
      WHILE (BV.ule 64 6 (V "acc_len")) (
        "acc_len" ::= BV.sub 64 (V "acc_len") 6 ;;
        "ch" ::= CALL "b64_byte_to_char" [BV.band 32 (BV.lshr 32 (V "acc") (V "acc_len")) 63] ;;
        "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.cast 8 (V "ch") ;;
        "b64_pos" ::= BV.add 64 (V "b64_pos") 1)) ;;
    WHEN (BV.ult 64 0 (V "acc_len")) (
      "ch" ::= CALL "b64_byte_to_char" [BV.band 32 (BV.shl 32 (V "acc") (BV.sub 64 6 (V "acc_len"))) 63] ;;
      "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.cast 8 (V "ch") ;;
      "b64_pos" ::= BV.add 64 (V "b64_pos") 1)) ;;
  WHEN (!? (BV.ule 64 (V "b64_pos") (V "b64_len"))) FAIL ;;
  WHILE (BV.ult 64 (V "b64_pos") (V "b64_len")) (
    "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.lit 8 61 ;;
    "b64_pos" ::= BV.add 64 (V "b64_pos") 1) ;;
  "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.lit 8 0 ;;
  "b64_pos" ::= BV.add 64 (V "b64_pos") 1 ;;
  WHILE (BV.ult 64 (V "b64_pos") (V "b64_maxlen")) (
    "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.lit 8 0 ;;
    "b64_pos" ::= BV.add 64 (V "b64_pos") 1) ;;
  RETURN (V "b64")

/-- codecs.c:184-248. -/
def sodium_bin2base64 : Proc :=
  proc ["b64", "b64_maxlen", "bin", "bin_len", "variant"] ["acc_len", "b64_len", "b64_pos", "bin_pos", "nibbles", "remainder", "acc", "ch"] sodium_bin2base64Body

def «_sodium_base642bin_skip_paddingBody» : Cmd :=
  WHILE (BV.ult 64 0 (V "padding_len")) (
    WHEN (BV.ule 64 (V "b64_len") (A "mem" (V "b64_pos_p"))) (
      G "errno" ::= 34 ;;
      RETURN (-1)) ;;
    "c" ::= BV.ashr 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "b64" + A "mem" (V "b64_pos_p")))) 24) 24 ;;
    IF (BV.eq 32 (V "c") 61) (
      "padding_len" ::= BV.sub 64 (V "padding_len") 1) (
      "found" ::= 0 ;;
      WHEN (V "ignore" !=? 0) ("found" ::= CALL "strchr" [V "ignore", V "c"]) ;;
      WHEN (V "ignore" ==? 0 ||? V "found" ==? 0) (
        G "errno" ::= 22 ;;
        RETURN (-1))) ;;
    "mem"⟦V "b64_pos_p"⟧ ::= BV.add 64 (A "mem" (V "b64_pos_p")) 1) ;;
  RETURN 0

/-- codecs.c:250-273. -/
def «_sodium_base642bin_skip_padding» : Proc :=
  proc ["b64", "b64_len", "b64_pos_p", "ignore", "padding_len"] ["c", "found"] «_sodium_base642bin_skip_paddingBody»

def sodium_base642binBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "b64_pos_p" ::= CALL "arena_alloc" [1] ;;
  WHEN (V "b64_pos_p" <? 0) FAIL ;;
  "acc_len" ::= BV.lit 64 0 ;;
  "mem"⟦V "b64_pos_p"⟧ ::= BV.lit 64 0 ;;
  "bin_pos" ::= BV.lit 64 0 ;;
  "ret" ::= 0 ;;
  "acc" ::= BV.lit 32 0 ;;
  CALL "sodium_base64_check_variant" [V "variant"] ;;
  "is_urlsafe" ::= BV.band 32 (V "variant") 4 ;;
  "brk" ::= 0 ;;
  WHILE (V "brk" ==? 0 &&? BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len")) (
    "c" ::= BV.ashr 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "b64" + A "mem" (V "b64_pos_p")))) 24) 24 ;;
    IF (V "is_urlsafe" !=? 0) (
      "d" ::= CALL "b64_urlsafe_char_to_byte" [V "c"]) (
      "d" ::= CALL "b64_char_to_byte" [V "c"]) ;;
    IF (BV.eq 32 (V "d") 255) (
      "found" ::= 0 ;;
      WHEN (V "ignore" !=? 0) ("found" ::= CALL "strchr" [V "ignore", V "c"]) ;;
      IF (V "ignore" !=? 0 &&? V "found" !=? 0) (
        "mem"⟦V "b64_pos_p"⟧ ::= BV.add 64 (A "mem" (V "b64_pos_p")) 1) (
        "brk" ::= 1)) (
      "acc" ::= BV.add 32 (BV.shl 32 (V "acc") 6) (V "d") ;;
      "acc_len" ::= BV.add 64 (V "acc_len") 6 ;;
      WHEN (BV.ule 64 8 (V "acc_len")) (
        "acc_len" ::= BV.sub 64 (V "acc_len") 8 ;;
        IF (BV.ule 64 (V "bin_maxlen") (V "bin_pos")) (
          G "errno" ::= 34 ;;
          "ret" ::= -1 ;;
          "brk" ::= 1) (
          "mem"⟦V "bin" + V "bin_pos"⟧ ::= BV.cast 8 (BV.band 32 (BV.lshr 32 (V "acc") (V "acc_len")) 255) ;;
          "bin_pos" ::= BV.add 64 (V "bin_pos") 1)) ;;
      WHEN (V "brk" ==? 0) ("mem"⟦V "b64_pos_p"⟧ ::= BV.add 64 (A "mem" (V "b64_pos_p")) 1))) ;;
  IF (BV.ult 64 4 (V "acc_len") ||? !? (BV.eq 32 (BV.band 32 (V "acc") (BV.sub 32 (BV.shl 32 1 (V "acc_len")) 1)) 0)) (
    "ret" ::= -1) (
    WHEN (V "ret" ==? 0 &&? BV.eq 32 (BV.band 32 (V "variant") 2) 0) (
      "ret" ::= CALL "_sodium_base642bin_skip_padding" [V "b64", V "b64_len", V "b64_pos_p", V "ignore", BV.udiv 64 (V "acc_len") 2])) ;;
  IF (V "ret" !=? 0) (
    "bin_pos" ::= BV.lit 64 0) (
    WHEN (V "ignore" !=? 0) (
      "found" ::= 0 ;;
      WHEN (BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len")) (
        "found" ::= CALL "strchr" [V "ignore", BV.ashr 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "b64" + A "mem" (V "b64_pos_p")))) 24) 24]) ;;
      WHILE (BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len") &&? V "found" !=? 0) (
        "mem"⟦V "b64_pos_p"⟧ ::= BV.add 64 (A "mem" (V "b64_pos_p")) 1 ;;
        "found" ::= 0 ;;
        WHEN (BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len")) (
          "found" ::= CALL "strchr" [V "ignore", BV.ashr 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "b64" + A "mem" (V "b64_pos_p")))) 24) 24])))) ;;
  IF (V "b64_end" !=? 0) (
    "mem"⟦V "b64_end"⟧ ::= V "b64" + A "mem" (V "b64_pos_p")) (
    WHEN (!? (BV.eq 64 (A "mem" (V "b64_pos_p")) (V "b64_len"))) (
      G "errno" ::= 22 ;;
      "ret" ::= -1)) ;;
  WHEN (V "bin_len" !=? 0) ("mem"⟦V "bin_len"⟧ ::= V "bin_pos") ;;
  G "heap_top" ::= V "mark" ;;
  RETURN (V "ret")

/-- codecs.c:275-343. -/
def sodium_base642bin : Proc :=
  proc ["bin", "bin_maxlen", "b64", "b64_len", "ignore", "bin_len", "b64_end", "variant"] ["acc_len", "mark", "b64_pos_p", "bin_pos", "is_urlsafe", "ret", "acc", "d", "c", "brk", "found"] sodium_base642binBody

def sodium_bin2hexBody : Cmd :=
  "i" ::= BV.lit 64 0 ;;
  WHEN (BV.ule 64 9223372036854775807 (V "bin_len") ||? BV.ule 64 (V "hex_maxlen") (BV.mul 64 (V "bin_len") 2)) (
    FAIL) ;;
  WHILE (BV.ult 64 (V "i") (V "bin_len")) (
    "c" ::= BV.band 32 (BV.cast 8 (A "mem" (V "bin" + V "i"))) 15 ;;
    "b" ::= BV.lshr 32 (BV.cast 8 (A "mem" (V "bin" + V "i"))) 4 ;;
    "x" ::= BV.bor 32 (BV.shl 32 (BV.cast 8 (BV.add 32 (BV.add 32 87 (V "c")) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 10) 8) (BV.compl 32 38)))) 8) (BV.cast 8 (BV.add 32 (BV.add 32 87 (V "b")) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "b") 10) 8) (BV.compl 32 38)))) ;;
    "mem"⟦V "hex" + BV.mul 64 (V "i") 2⟧ ::= BV.cast 8 (V "x") ;;
    "x" ::= BV.lshr 32 (V "x") 8 ;;
    "mem"⟦V "hex" + BV.add 64 (BV.mul 64 (V "i") 2) 1⟧ ::= BV.cast 8 (V "x") ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  "mem"⟦V "hex" + BV.mul 64 (V "i") 2⟧ ::= BV.lit 8 0 ;;
  RETURN (V "hex")

/-- codecs.c:14-39. -/
def sodium_bin2hex : Proc :=
  proc ["hex", "hex_maxlen", "bin", "bin_len"] ["i", "x", "b", "c"] sodium_bin2hexBody

def sodium_hex2binBody : Cmd :=
  "bin_pos" ::= BV.lit 64 0 ;;
  "hex_pos" ::= BV.lit 64 0 ;;
  "ret" ::= 0 ;;
  "c_acc" ::= BV.lit 8 0 ;;
  "state" ::= BV.lit 8 0 ;;
  "brk" ::= 0 ;;
  WHILE (V "brk" ==? 0 &&? BV.ult 64 (V "hex_pos") (V "hex_len")) (
    "c" ::= BV.cast 8 (A "mem" (V "hex" + V "hex_pos")) ;;
    "c_num" ::= BV.cast 8 (BV.xor 32 (V "c") 48) ;;
    "c_num0" ::= BV.cast 8 (BV.lshr 32 (BV.sub 32 (V "c_num") 10) 8) ;;
    "c_alpha" ::= BV.cast 8 (BV.sub 32 (BV.band 32 (V "c") (BV.compl 32 32)) 55) ;;
    "c_alpha0" ::= BV.cast 8 (BV.lshr 32 (BV.xor 32 (BV.sub 32 (V "c_alpha") 10) (BV.sub 32 (V "c_alpha") 16)) 8) ;;
    IF (BV.eq 32 (BV.bor 32 (V "c_num0") (V "c_alpha0")) 0) (
      "found" ::= 0 ;;
      WHEN (V "ignore" !=? 0 &&? BV.eq 8 (V "state") 0) (
        "found" ::= CALL "strchr" [V "ignore", V "c"]) ;;
      IF (V "ignore" !=? 0 &&? BV.eq 8 (V "state") 0 &&? V "found" !=? 0) (
        "hex_pos" ::= BV.add 64 (V "hex_pos") 1) (
        "brk" ::= 1)) (
      "c_val" ::= BV.cast 8 (BV.bor 32 (BV.band 32 (V "c_num0") (V "c_num")) (BV.band 32 (V "c_alpha0") (V "c_alpha"))) ;;
      IF (BV.ule 64 (V "bin_maxlen") (V "bin_pos")) (
        "ret" ::= -1 ;;
        G "errno" ::= 34 ;;
        "brk" ::= 1) (
        IF (BV.eq 8 (V "state") 0) (
          "c_acc" ::= BV.cast 8 (BV.mul 32 (V "c_val") 16)) (
          "mem"⟦V "bin" + V "bin_pos"⟧ ::= BV.cast 8 (BV.bor 32 (V "c_acc") (V "c_val")) ;;
          "bin_pos" ::= BV.add 64 (V "bin_pos") 1) ;;
        "state" ::= BV.cast 8 (BV.compl 32 (V "state")) ;;
        "hex_pos" ::= BV.add 64 (V "hex_pos") 1))) ;;
  WHEN (!? (BV.eq 8 (V "state") 0)) (
    "hex_pos" ::= BV.sub 64 (V "hex_pos") 1 ;;
    G "errno" ::= 22 ;;
    "ret" ::= -1) ;;
  WHEN (V "ret" !=? 0) ("bin_pos" ::= BV.lit 64 0) ;;
  IF (V "hex_end" !=? 0) (
    "mem"⟦V "hex_end"⟧ ::= V "hex" + V "hex_pos") (
    WHEN (!? (BV.eq 64 (V "hex_pos") (V "hex_len"))) (
      G "errno" ::= 22 ;;
      "ret" ::= -1)) ;;
  WHEN (V "bin_len" !=? 0) ("mem"⟦V "bin_len"⟧ ::= V "bin_pos") ;;
  RETURN (V "ret")

/-- codecs.c:41-102. -/
def sodium_hex2bin : Proc :=
  proc ["bin", "bin_maxlen", "hex", "hex_len", "ignore", "bin_len", "hex_end"] ["bin_pos", "hex_pos", "ret", "c", "c_acc", "c_alpha0", "c_alpha", "c_num0", "c_num", "c_val", "state", "brk", "found"] sodium_hex2binBody

def strchrBody : Cmd :=
  WHILE BExpr.tt (
    "ch" ::= BV.cast 8 (A "mem" (V "s")) ;;
    WHEN (BV.eq 8 (V "ch") (BV.cast 8 (V "c"))) (RETURN (V "s")) ;;
    WHEN (BV.eq 8 (V "ch") 0) (RETURN 0) ;;
    "s" ::= V "s" + 1)

/-- `char *strchr(const char *s, int c)`. -/
def strchr : Proc :=
  proc ["s", "c"] ["ch"] strchrBody

def strlenBody : Cmd :=
  "n" ::= BV.lit 64 0 ;;
  WHILE (!? (BV.eq 8 (A "mem" (V "s" + V "n")) 0)) ("n" ::= BV.add 64 (V "n") 1) ;;
  RETURN (V "n")

/-- `size_t strlen(const char *s)`. -/
def strlen : Proc :=
  proc ["s"] ["n"] strlenBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  (("b64_byte_to_char" : PName), b64_byte_to_char),
  (("b64_char_to_byte" : PName), b64_char_to_byte),
  (("b64_byte_to_urlsafe_char" : PName), b64_byte_to_urlsafe_char),
  (("b64_urlsafe_char_to_byte" : PName), b64_urlsafe_char_to_byte),
  (("sodium_base64_check_variant" : PName), sodium_base64_check_variant),
  (("sodium_base64_encoded_len" : PName), sodium_base64_encoded_len),
  (("sodium_bin2base64" : PName), sodium_bin2base64),
  (("_sodium_base642bin_skip_padding" : PName), «_sodium_base642bin_skip_padding»),
  (("sodium_base642bin" : PName), sodium_base642bin),
  (("sodium_bin2hex" : PName), sodium_bin2hex),
  (("sodium_hex2bin" : PName), sodium_hex2bin),
  (("strchr" : PName), strchr),
  (("strlen" : PName), strlen),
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
def ints : List GVar := [("mem_cap" : GVar), ("heap_top" : GVar), ("errno" : GVar), ("rt_arena_base" : GVar), ("rt_bin" : GVar), ("rt_bin_len" : GVar), ("rt_variant" : GVar), ("rt_b64" : GVar), ("rt_b64_cap" : GVar), ("rt_b64_out" : GVar), ("rt_hex" : GVar), ("rt_hex_cap" : GVar), ("rt_hex_out" : GVar), ("rt_len_ptr" : GVar), ("rt_enc_len" : GVar), ("rt_b64_ret" : GVar), ("rt_b64_strlen" : GVar), ("rt_b64_res" : GVar), ("rt_b64_out_len" : GVar), ("rt_hex_ret" : GVar), ("rt_hex_strlen" : GVar), ("rt_hex_res" : GVar), ("rt_hex_out_len" : GVar)]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

def roundTripProgramMain : Cmd :=
  CALL "arena_reset" [G "rt_arena_base"] ;;
  ("rv" ::= CALL "sodium_base64_encoded_len" [G "rt_bin_len", G "rt_variant"] ;;
   G "rt_enc_len" ::= V "rv") ;;
  ("rv" ::= CALL "sodium_bin2base64" [G "rt_b64", G "rt_b64_cap", G "rt_bin", G "rt_bin_len", G "rt_variant"] ;;
   G "rt_b64_ret" ::= V "rv") ;;
  ("rv" ::= CALL "strlen" [G "rt_b64"] ;;
   G "rt_b64_strlen" ::= V "rv") ;;
  ("rv" ::= CALL "sodium_base642bin" [G "rt_b64_out", G "rt_bin_len", G "rt_b64", G "rt_b64_strlen", 0, G "rt_len_ptr", 0, G "rt_variant"] ;;
   G "rt_b64_res" ::= V "rv") ;;
  G "rt_b64_out_len" ::= A "mem" (G "rt_len_ptr") ;;
  ("rv" ::= CALL "sodium_bin2hex" [G "rt_hex", G "rt_hex_cap", G "rt_bin", G "rt_bin_len"] ;;
   G "rt_hex_ret" ::= V "rv") ;;
  ("rv" ::= CALL "strlen" [G "rt_hex"] ;;
   G "rt_hex_strlen" ::= V "rv") ;;
  ("rv" ::= CALL "sodium_hex2bin" [G "rt_hex_out", G "rt_bin_len", G "rt_hex", G "rt_hex_strlen", 0, G "rt_len_ptr", 0] ;;
   G "rt_hex_res" ::= V "rv") ;;
  G "rt_hex_out_len" ::= A "mem" (G "rt_len_ptr")

def roundTripProgram : Program where
  ints := ints
  arrays := arrays
  procs := ("main", proc [] ["rv"] roundTripProgramMain) :: procs
  main := "main"

end LHL.Bench.Clib.Sodium
