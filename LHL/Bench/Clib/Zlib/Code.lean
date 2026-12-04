/-
  SPDX-License-Identifier: Zlib

  zlib 1.3.1: compress2, uncompress2 and what they reach.

  The transcribed C functions as LHL procedures, and the drivers of the
  library's claim as LHL programs.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  `mem` is one array; a pointer is a cell offset, cell zero is null, a
  structure is a block of cells with constant field offsets, and C widths
  are explicit bit-vector operations.  The arena is monotone: the driver
  runs one `compress2` and one `uncompress2`, and every allocation dies at
  the matching `deflateEnd`/`inflateEnd`, so resetting the arena at the
  next top-level call frees them.  zlib's static tables live at fixed
  addresses of `mem` after cell zero.
-/
import LHL.Core
import LHL.Notation
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Zlib

def compressBoundBody : Cmd :=
  RETURN (BV.add 64 (BV.add 64 (BV.add 64 (BV.add 64 (V "sourceLen") (BV.lshr 64 (V "sourceLen") 12)) (BV.lshr 64 (V "sourceLen") 14)) (BV.lshr 64 (V "sourceLen") 25)) 13)

def compressBound : Proc :=
  proc ["sourceLen"] [] compressBoundBody

def compress2Body : Cmd :=
  "source_len" ::= BV.cast 64 (V "sourceLen") ;;
  ("left" ::= BV.cast 64 (A "mem" (V "destLen")) ;;
   "mem"⟦V "destLen"⟧ ::= BV.lit 64 0 ;;
   "stream_ptr" ::= CALL "arena_alloc" [14] ;;
   WHEN (V "stream_ptr" <? 0) (RETURN (Expr.lit (-4))) ;;
   "mem"⟦V "stream_ptr" + 8⟧ ::= 0 ;;
   "mem"⟦V "stream_ptr" + 9⟧ ::= 0 ;;
   "mem"⟦V "stream_ptr" + 10⟧ ::= 0 ;;
   "err" ::= CALL "deflateInit" [V "stream_ptr", V "level", 186, 14] ;;
   WHEN (V "err" !=? 0) (RETURN (V "err")) ;;
   "mem"⟦V "stream_ptr" + 3⟧ ::= V "dest" ;;
   "mem"⟦V "stream_ptr" + 4⟧ ::= BV.lit 32 0 ;;
   "mem"⟦V "stream_ptr" + 0⟧ ::= V "source" ;;
   "mem"⟦V "stream_ptr" + 1⟧ ::= BV.lit 32 0) ;;
  ("err" ::= 0 ;;
   WHILE (V "err" ==? 0) (
     (WHEN (BV.eq 32 (A "mem" (V "stream_ptr" + 4)) 0) (
        IF (BV.ult 64 (BV.lit 64 4294967295) (V "left")) (
          "mem"⟦V "stream_ptr" + 4⟧ ::= BV.lit 32 4294967295) (
          "mem"⟦V "stream_ptr" + 4⟧ ::= BV.cast 32 (V "left")) ;;
        "left" ::= BV.sub 64 (V "left") (A "mem" (V "stream_ptr" + 4))) ;;
      WHEN (BV.eq 32 (A "mem" (V "stream_ptr" + 1)) 0) (
        IF (BV.ult 64 (BV.lit 64 4294967295) (V "source_len")) (
          "mem"⟦V "stream_ptr" + 1⟧ ::= BV.lit 32 4294967295) (
          "mem"⟦V "stream_ptr" + 1⟧ ::= BV.cast 32 (V "source_len")) ;;
        "source_len" ::= BV.sub 64 (V "source_len") (A "mem" (V "stream_ptr" + 1)))) ;;
     IF (!? (BV.eq 64 (V "source_len") 0)) ("flush" ::= 0) ("flush" ::= 4) ;;
     "err" ::= CALL "deflate" [V "stream_ptr", V "flush"])) ;;
  "mem"⟦V "destLen"⟧ ::= A "mem" (V "stream_ptr" + 5) ;;
  CALL "deflateEnd" [V "stream_ptr"] ;;
  IF (V "err" ==? 1) (RETURN 0) (RETURN (V "err"))

def compress2 : Proc :=
  proc ["dest", "destLen", "source", "sourceLen", "level"] ["stream_ptr", "err", "left", "source_len", "flush"] compress2Body

def compressBody : Cmd :=
  "result" ::= CALL "compress2" [V "dest", V "destLen", V "source", V "sourceLen", Expr.lit (-1)] ;;
  RETURN (V "result")

def compress : Proc :=
  proc ["dest", "destLen", "source", "sourceLen"] ["result"] compressBody

def deflate_storedBody : Cmd :=
  "strm" ::= A "mem" (V "state_ptr" + 0) ;;
  "min_block" ::= BV.sub 32 (A "mem" (V "state_ptr" + 3)) 5 ;;
  WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 11)) (V "min_block")) (
    "min_block" ::= A "mem" (V "state_ptr" + 11)) ;;
  "last" ::= 0 ;;
  "used" ::= BV.cast 32 (A "mem" (V "strm" + 1)) ;;
  ("direct" ::= 1 ;;
   WHILE (V "direct" ==? 1 &&? V "last" ==? 0) (
     ("len" ::= BV.lit 32 65535 ;;
      "have" ::= BV.lshr 32 (BV.add 32 (A "mem" (V "state_ptr" + 2565)) 42) 3 ;;
      IF (BV.ult 32 (A "mem" (V "strm" + 4)) (V "have")) (
        "direct" ::= 0) (
        "have" ::= BV.sub 32 (A "mem" (V "strm" + 4)) (V "have") ;;
        "left" ::= BV.cast 32 (A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
        WHEN (BV.ult 32 (BV.add 32 (V "left") (A "mem" (V "strm" + 1))) (V "len")) (
          "len" ::= BV.add 32 (V "left") (A "mem" (V "strm" + 1))) ;;
        WHEN (BV.ult 32 (V "have") (V "len")) ("len" ::= V "have") ;;
        WHEN (BV.ult 32 (V "len") (V "min_block") &&? (BV.eq 32 (V "len") 0 &&? V "flush" !=? 4 ||? V "flush" ==? 0 ||? !? (BV.eq 32 (V "len") (BV.add 32 (V "left") (A "mem" (V "strm" + 1)))))) (
          "direct" ::= 0))) ;;
     WHEN (V "direct" ==? 1) (
       (IF (V "flush" ==? 4 &&? BV.eq 32 (V "len") (BV.add 32 (V "left") (A "mem" (V "strm" + 1)))) (
          "last" ::= 1) (
          "last" ::= 0) ;;
        CALL "tr_stored_block" [V "state_ptr", 0, 0, V "last"] ;;
        "pending_index" ::= BV.sub 64 (A "mem" (V "state_ptr" + 5)) 4 ;;
        "mem"⟦A "mem" (V "state_ptr" + 2) + V "pending_index"⟧ ::= BV.cast 8 (V "len") ;;
        "mem"⟦A "mem" (V "state_ptr" + 2) + V "pending_index" + 1⟧ ::= BV.cast 8 (BV.lshr 32 (V "len") 8) ;;
        "mem"⟦A "mem" (V "state_ptr" + 2) + V "pending_index" + 2⟧ ::= BV.cast 8 (BV.compl 32 (V "len")) ;;
        "mem"⟦A "mem" (V "state_ptr" + 2) + V "pending_index" + 3⟧ ::= BV.cast 8 (BV.lshr 32 (BV.compl 32 (V "len")) 8) ;;
        CALL "flush_pending" [V "strm"]) ;;
       WHEN (!? (BV.eq 32 (V "left") 0)) (
         WHEN (BV.ult 32 (V "len") (V "left")) ("left" ::= V "len") ;;
         CALL "zmemcpy" [A "mem" (V "strm" + 3), A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23), V "left"] ;;
         "mem"⟦V "strm" + 3⟧ ::= A "mem" (V "strm" + 3) + V "left" ;;
         "mem"⟦V "strm" + 4⟧ ::= BV.sub 32 (A "mem" (V "strm" + 4)) (V "left") ;;
         "mem"⟦V "strm" + 5⟧ ::= BV.add 64 (A "mem" (V "strm" + 5)) (V "left") ;;
         "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 23) + V "left" ;;
         "len" ::= BV.sub 32 (V "len") (V "left")) ;;
       WHEN (!? (BV.eq 32 (V "len") 0)) (
         "read_len" ::= CALL "read_buf" [V "strm", A "mem" (V "strm" + 3), V "len"] ;;
         "mem"⟦V "strm" + 3⟧ ::= A "mem" (V "strm" + 3) + V "read_len" ;;
         "mem"⟦V "strm" + 4⟧ ::= BV.sub 32 (A "mem" (V "strm" + 4)) (V "read_len") ;;
         "mem"⟦V "strm" + 5⟧ ::= BV.add 64 (A "mem" (V "strm" + 5)) (V "read_len"))))) ;;
  ("used" ::= BV.sub 32 (V "used") (A "mem" (V "strm" + 1)) ;;
   WHEN (!? (BV.eq 32 (V "used") 0)) (
     IF (BV.ule 32 (A "mem" (V "state_ptr" + 11)) (V "used")) (
       "mem"⟦V "state_ptr" + 2562⟧ ::= BV.lit 32 2 ;;
       CALL "zmemcpy" [A "mem" (V "state_ptr" + 14), A "mem" (V "strm" + 0) - A "mem" (V "state_ptr" + 11), A "mem" (V "state_ptr" + 11)] ;;
       "mem"⟦V "state_ptr" + 27⟧ ::= A "mem" (V "state_ptr" + 11) ;;
       "mem"⟦V "state_ptr" + 2563⟧ ::= A "mem" (V "state_ptr" + 27)) (
       WHEN (BV.ule 64 (BV.sub 64 (A "mem" (V "state_ptr" + 15)) (A "mem" (V "state_ptr" + 27))) (V "used")) (
         "mem"⟦V "state_ptr" + 27⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 11)) ;;
         CALL "zmemcpy" [A "mem" (V "state_ptr" + 14), A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 11), A "mem" (V "state_ptr" + 27)] ;;
         WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 2562)) 2) (
           "mem"⟦V "state_ptr" + 2562⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 2562)) 1) ;;
         WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 2563))) (
           "mem"⟦V "state_ptr" + 2563⟧ ::= A "mem" (V "state_ptr" + 27))) ;;
       CALL "zmemcpy" [A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27), A "mem" (V "strm" + 0) - V "used", V "used"] ;;
       "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) (V "used") ;;
       "room" ::= BV.sub 32 (A "mem" (V "state_ptr" + 11)) (A "mem" (V "state_ptr" + 2563)) ;;
       WHEN (BV.ult 32 (V "room") (V "used")) ("used" ::= V "room") ;;
       "mem"⟦V "state_ptr" + 2563⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 2563)) (V "used")) ;;
     "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27)) ;;
   WHEN (BV.ult 64 (A "mem" (V "state_ptr" + 2566)) (A "mem" (V "state_ptr" + 27))) (
     "mem"⟦V "state_ptr" + 2566⟧ ::= A "mem" (V "state_ptr" + 27))) ;;
  WHEN (V "last" !=? 0) (RETURN 3) ;;
  WHEN (V "flush" !=? 0 &&? V "flush" !=? 4 &&? A "mem" (V "strm" + 1) ==? 0 &&? A "mem" (V "state_ptr" + 27) ==? A "mem" (V "state_ptr" + 23)) (
    RETURN 1) ;;
  ("have" ::= BV.cast 32 (A "mem" (V "state_ptr" + 15) - A "mem" (V "state_ptr" + 27)) ;;
   WHEN (BV.ult 32 (V "have") (A "mem" (V "strm" + 1)) &&? !? (A "mem" (V "state_ptr" + 11) >? A "mem" (V "state_ptr" + 23))) (
     "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 23) - A "mem" (V "state_ptr" + 11) ;;
     "mem"⟦V "state_ptr" + 27⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 11)) ;;
     CALL "zmemcpy" [A "mem" (V "state_ptr" + 14), A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 11), A "mem" (V "state_ptr" + 27)] ;;
     WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 2562)) 2) (
       "mem"⟦V "state_ptr" + 2562⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 2562)) 1) ;;
     "have" ::= BV.add 32 (V "have") (A "mem" (V "state_ptr" + 11)) ;;
     WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 2563))) (
       "mem"⟦V "state_ptr" + 2563⟧ ::= A "mem" (V "state_ptr" + 27))) ;;
   WHEN (BV.ult 32 (A "mem" (V "strm" + 1)) (V "have")) (
     "have" ::= BV.cast 32 (A "mem" (V "strm" + 1))) ;;
   WHEN (!? (BV.eq 32 (V "have") 0)) (
     "read_len" ::= CALL "read_buf" [V "strm", A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27), V "have"] ;;
     "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) (V "read_len") ;;
     "room" ::= BV.sub 32 (A "mem" (V "state_ptr" + 11)) (A "mem" (V "state_ptr" + 2563)) ;;
     WHEN (BV.ult 32 (V "room") (V "read_len")) ("read_len" ::= V "room") ;;
     "mem"⟦V "state_ptr" + 2563⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 2563)) (V "read_len")) ;;
   WHEN (BV.ult 64 (A "mem" (V "state_ptr" + 2566)) (A "mem" (V "state_ptr" + 27))) (
     "mem"⟦V "state_ptr" + 2566⟧ ::= A "mem" (V "state_ptr" + 27)) ;;
   "have" ::= BV.lshr 32 (BV.add 32 (A "mem" (V "state_ptr" + 2565)) 42) 3 ;;
   "have" ::= BV.sub 32 (A "mem" (V "state_ptr" + 3)) (V "have") ;;
   WHEN (BV.ult 32 65535 (V "have")) ("have" ::= 65535) ;;
   "min_block" ::= V "have" ;;
   WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 11)) (V "min_block")) (
     "min_block" ::= A "mem" (V "state_ptr" + 11)) ;;
   "left" ::= BV.cast 32 (A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
   WHEN (BV.ule 32 (V "min_block") (V "left") ||? (!? (BV.eq 32 (V "left") 0) ||? V "flush" ==? 4) &&? V "flush" !=? 0 &&? BV.eq 32 (A "mem" (V "strm" + 1)) 0 &&? BV.ule 32 (V "left") (V "have")) (
     "len" ::= V "left" ;;
     WHEN (BV.ult 32 (V "have") (V "len")) ("len" ::= V "have") ;;
     IF (V "flush" ==? 4 &&? BV.eq 32 (A "mem" (V "strm" + 1)) 0 &&? BV.eq 32 (V "len") (V "left")) (
       "last" ::= 1) (
       "last" ::= 0) ;;
     CALL "tr_stored_block" [V "state_ptr", A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23), V "len", V "last"] ;;
     "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 23) + V "len" ;;
     CALL "flush_pending" [V "strm"])) ;;
  IF (V "last" !=? 0) (RETURN 2) (RETURN 0)

def deflate_stored : Proc :=
  proc ["state_ptr", "flush"] ["strm", "min_block", "len", "left", "have", "last", "used", "direct", "pending_index", "read_len", "room"] deflate_storedBody

def deflateBody : Cmd :=
  ("checked" ::= CALL "deflateStateCheck" [V "strm"] ;;
   WHEN (V "checked" !=? 0 ||? V "flush" <? 0 ||? V "flush" >? 5) (RETURN (Expr.lit (-2))) ;;
   "state_ptr" ::= A "mem" (V "strm" + 7) ;;
   WHEN (A "mem" (V "strm" + 3) ==? 0 ||? A "mem" (V "strm" + 1) !=? 0 &&? A "mem" (V "strm" + 0) ==? 0 ||? A "mem" (V "state_ptr" + 1) ==? 666 &&? V "flush" !=? 4) (
     RETURN (Expr.lit (-2))) ;;
   WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN (Expr.lit (-5)))) ;;
  ("old_flush" ::= A "mem" (V "state_ptr" + 10) ;;
   "mem"⟦V "state_ptr" + 10⟧ ::= V "flush" ;;
   IF (A "mem" (V "state_ptr" + 5) !=? 0) (
     CALL "flush_pending" [V "strm"] ;;
     WHEN (A "mem" (V "strm" + 4) ==? 0) (
       "mem"⟦V "state_ptr" + 10⟧ ::= -1 ;;
       RETURN 0)) (
     "flush_rank" ::= V "flush" * 2 ;;
     WHEN (V "flush" >? 4) ("flush_rank" ::= V "flush_rank" - 9) ;;
     "old_rank" ::= V "old_flush" * 2 ;;
     WHEN (V "old_flush" >? 4) ("old_rank" ::= V "old_rank" - 9) ;;
     WHEN (A "mem" (V "strm" + 1) ==? 0 &&? V "flush_rank" <=? V "old_rank" &&? V "flush" !=? 4) (
       RETURN (Expr.lit (-5)))) ;;
   WHEN (A "mem" (V "state_ptr" + 1) ==? 666 &&? A "mem" (V "strm" + 1) !=? 0) (
     RETURN (Expr.lit (-5)))) ;;
  (WHEN (A "mem" (V "state_ptr" + 1) ==? 42 &&? A "mem" (V "state_ptr" + 6) ==? 0) (
     "mem"⟦V "state_ptr" + 1⟧ ::= 113) ;;
   WHEN (A "mem" (V "state_ptr" + 1) ==? 42) (
     "header" ::= BV.shl 32 (BV.add 32 8 (BV.shl 32 (BV.sub 32 (A "mem" (V "state_ptr" + 12)) 8) 4)) 8 ;;
     IF (BV.ule 32 2 (A "mem" (V "state_ptr" + 34)) ||? A "mem" (V "state_ptr" + 33) <? 2) (
       "level_flags" ::= 0) (
       IF (A "mem" (V "state_ptr" + 33) <? 6) (
         "level_flags" ::= 1) (
         IF (A "mem" (V "state_ptr" + 33) ==? 6) ("level_flags" ::= 2) ("level_flags" ::= 3))) ;;
     "header" ::= BV.bor 32 (V "header") (BV.shl 32 (V "level_flags") 6) ;;
     WHEN (A "mem" (V "state_ptr" + 27) !=? 0) ("header" ::= BV.bor 32 (V "header") 32) ;;
     "header" ::= BV.add 32 (V "header") (BV.sub 32 31 (BV.urem 32 (V "header") 31)) ;;
     CALL "put_short_msb" [V "state_ptr", V "header"] ;;
     WHEN (A "mem" (V "state_ptr" + 27) !=? 0) (
       CALL "put_short_msb" [V "state_ptr", BV.lshr 32 (A "mem" (V "strm" + 12)) 16] ;;
       CALL "put_short_msb" [V "state_ptr", BV.band 32 (A "mem" (V "strm" + 12)) 65535]) ;;
     "checksum" ::= CALL "adler32" [0, 0, 0] ;;
     "mem"⟦V "strm" + 12⟧ ::= V "checksum" ;;
     "mem"⟦V "state_ptr" + 1⟧ ::= 113 ;;
     CALL "flush_pending" [V "strm"] ;;
     WHEN (A "mem" (V "state_ptr" + 5) !=? 0) (
       "mem"⟦V "state_ptr" + 10⟧ ::= -1 ;;
       RETURN 0))) ;;
  WHEN (A "mem" (V "strm" + 1) !=? 0 ||? A "mem" (V "state_ptr" + 29) !=? 0 ||? V "flush" !=? 0 &&? A "mem" (V "state_ptr" + 1) !=? 666) (
    IF (A "mem" (V "state_ptr" + 33) ==? 0) (
      "bstate" ::= CALL "deflate_stored" [V "state_ptr", V "flush"]) (
      IF (A "mem" (V "state_ptr" + 34) ==? 2) (
        "bstate" ::= CALL "deflate_huff" [V "state_ptr", V "flush"]) (
        IF (A "mem" (V "state_ptr" + 34) ==? 3) (
          "bstate" ::= CALL "deflate_rle" [V "state_ptr", V "flush"]) (
          IF (BV.ule 32 (A "mem" (V "state_ptr" + 33)) 3) (
            "bstate" ::= CALL "deflate_fast" [V "state_ptr", V "flush"]) (
            "bstate" ::= CALL "deflate_slow" [V "state_ptr", V "flush"])))) ;;
    WHEN (V "bstate" ==? 2 ||? V "bstate" ==? 3) ("mem"⟦V "state_ptr" + 1⟧ ::= 666) ;;
    WHEN (V "bstate" ==? 0 ||? V "bstate" ==? 2) (
      WHEN (A "mem" (V "strm" + 4) ==? 0) ("mem"⟦V "state_ptr" + 10⟧ ::= -1) ;;
      RETURN 0) ;;
    WHEN (V "bstate" ==? 1) (
      CALL "flush_pending" [V "strm"] ;;
      WHEN (A "mem" (V "strm" + 4) ==? 0) (
        "mem"⟦V "state_ptr" + 10⟧ ::= -1 ;;
        RETURN 0))) ;;
  WHEN (V "flush" !=? 4) (RETURN 0) ;;
  WHEN (A "mem" (V "state_ptr" + 6) <=? 0) (RETURN 1) ;;
  CALL "put_short_msb" [V "state_ptr", BV.lshr 32 (A "mem" (V "strm" + 12)) 16] ;;
  CALL "put_short_msb" [V "state_ptr", BV.band 32 (A "mem" (V "strm" + 12)) 65535] ;;
  CALL "flush_pending" [V "strm"] ;;
  WHEN (A "mem" (V "state_ptr" + 6) >? 0) (
    "mem"⟦V "state_ptr" + 6⟧ ::= -A "mem" (V "state_ptr" + 6)) ;;
  IF (A "mem" (V "state_ptr" + 5) !=? 0) (RETURN 0) (RETURN 1)

def deflate : Proc :=
  proc ["strm", "flush"] ["checked", "state_ptr", "old_flush", "flush_rank", "old_rank", "header", "level_flags", "checksum", "bstate"] deflateBody

def deflate_rleBody : Cmd :=
  "strm" ::= A "mem" (V "state_ptr" + 0) ;;
  "running" ::= 1 ;;
  WHILE (V "running" ==? 1) (
    WHEN (BV.ule 32 (A "mem" (V "state_ptr" + 29)) 258) (
      CALL "fill_window" [V "state_ptr"] ;;
      WHEN (BV.ule 32 (A "mem" (V "state_ptr" + 29)) 258 &&? V "flush" ==? 0) (RETURN 0) ;;
      WHEN (A "mem" (V "state_ptr" + 29) ==? 0) ("running" ::= 0)) ;;
    WHEN (V "running" ==? 1) (
      ("mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 0 ;;
       WHEN (BV.ule 32 3 (A "mem" (V "state_ptr" + 29)) &&? A "mem" (V "state_ptr" + 27) >? 0) (
         "scan" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27) - 1 ;;
         "previous" ::= BV.cast 8 (A "mem" (V "scan")) ;;
         "scan" ::= V "scan" + 1 ;;
         WHEN (BV.eq 8 (V "previous") (A "mem" (V "scan")) &&? BV.eq 8 (V "previous") (A "mem" (V "scan" + 1)) &&? BV.eq 8 (V "previous") (A "mem" (V "scan" + 2))) (
           "strend" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27) + 258 ;;
           "scan" ::= V "scan" + 2 ;;
           "scanning" ::= 1 ;;
           WHILE (V "scanning" ==? 1 &&? V "scan" <? V "strend") (
             "scan" ::= V "scan" + 1 ;;
             WHEN (!? (BV.eq 8 (V "previous") (A "mem" (V "scan")))) ("scanning" ::= 0)) ;;
           "mem"⟦V "state_ptr" + 24⟧ ::= BV.sub 32 258 (V "strend" - V "scan") ;;
           WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 29)) (A "mem" (V "state_ptr" + 24))) (
             "mem"⟦V "state_ptr" + 24⟧ ::= A "mem" (V "state_ptr" + 29))))) ;;
      IF (BV.ule 32 3 (A "mem" (V "state_ptr" + 24))) (
        "block_full" ::= CALL "tr_tally" [V "state_ptr", 1, BV.sub 32 (A "mem" (V "state_ptr" + 24)) 3] ;;
        "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) (A "mem" (V "state_ptr" + 24)) ;;
        "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 24)) ;;
        "mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 0) (
        "block_full" ::= CALL "tr_tally" [V "state_ptr", 0, A "mem" (A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27))] ;;
        "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) 1 ;;
        "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1) ;;
      WHEN (V "block_full" !=? 0) (
        ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
            "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
            "block_buf" ::= 0) ;;
          "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
         CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
         "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
         CALL "flush_pending" [V "strm"]) ;;
        WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)))) ;;
  "mem"⟦V "state_ptr" + 2563⟧ ::= BV.lit 32 0 ;;
  IF (V "flush" ==? 4) (
    ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
        "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
        "block_buf" ::= 0) ;;
      "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
     CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 1] ;;
     "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
     CALL "flush_pending" [V "strm"]) ;;
    IF (A "mem" (V "strm" + 4) ==? 0) (RETURN 2) (RETURN 3)) (
    WHEN (A "mem" (V "state_ptr" + 2558) !=? 0) (
      ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
          "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
          "block_buf" ::= 0) ;;
        "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
       CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
       "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
       CALL "flush_pending" [V "strm"]) ;;
      WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)) ;;
    RETURN 1)

def deflate_rle : Proc :=
  proc ["state_ptr", "flush"] ["strm", "running", "block_full", "block_buf", "stored_len", "scan", "previous", "strend", "scanning"] deflate_rleBody

def deflate_huffBody : Cmd :=
  "strm" ::= A "mem" (V "state_ptr" + 0) ;;
  "running" ::= 1 ;;
  WHILE (V "running" ==? 1) (
    WHEN (A "mem" (V "state_ptr" + 29) ==? 0) (
      CALL "fill_window" [V "state_ptr"] ;;
      WHEN (A "mem" (V "state_ptr" + 29) ==? 0) (
        WHEN (V "flush" ==? 0) (RETURN 0) ;;
        "running" ::= 0)) ;;
    WHEN (V "running" ==? 1) (
      "mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 0 ;;
      "block_full" ::= CALL "tr_tally" [V "state_ptr", 0, A "mem" (A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27))] ;;
      "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) 1 ;;
      "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1 ;;
      WHEN (V "block_full" !=? 0) (
        ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
            "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
            "block_buf" ::= 0) ;;
          "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
         CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
         "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
         CALL "flush_pending" [V "strm"]) ;;
        WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)))) ;;
  "mem"⟦V "state_ptr" + 2563⟧ ::= BV.lit 32 0 ;;
  IF (V "flush" ==? 4) (
    ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
        "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
        "block_buf" ::= 0) ;;
      "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
     CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 1] ;;
     "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
     CALL "flush_pending" [V "strm"]) ;;
    IF (A "mem" (V "strm" + 4) ==? 0) (RETURN 2) (RETURN 3)) (
    WHEN (A "mem" (V "state_ptr" + 2558) !=? 0) (
      ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
          "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
          "block_buf" ::= 0) ;;
        "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
       CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
       "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
       CALL "flush_pending" [V "strm"]) ;;
      WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)) ;;
    RETURN 1)

def deflate_huff : Proc :=
  proc ["state_ptr", "flush"] ["strm", "running", "block_full", "block_buf", "stored_len"] deflate_huffBody

def flush_pendingBody : Cmd :=
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  CALL "tr_flush_bits" [V "state_ptr"] ;;
  "len" ::= BV.cast 32 (A "mem" (V "state_ptr" + 5)) ;;
  WHEN (BV.ult 32 (A "mem" (V "strm" + 4)) (V "len")) (
    "len" ::= BV.cast 32 (A "mem" (V "strm" + 4))) ;;
  WHEN (BV.eq 32 (V "len") 0) RET ;;
  CALL "zmemcpy" [A "mem" (V "strm" + 3), A "mem" (V "state_ptr" + 4), V "len"] ;;
  "mem"⟦V "strm" + 3⟧ ::= A "mem" (V "strm" + 3) + V "len" ;;
  "mem"⟦V "state_ptr" + 4⟧ ::= A "mem" (V "state_ptr" + 4) + V "len" ;;
  "mem"⟦V "strm" + 5⟧ ::= BV.add 64 (A "mem" (V "strm" + 5)) (V "len") ;;
  "mem"⟦V "strm" + 4⟧ ::= BV.sub 32 (A "mem" (V "strm" + 4)) (V "len") ;;
  "mem"⟦V "state_ptr" + 5⟧ ::= BV.sub 64 (A "mem" (V "state_ptr" + 5)) (V "len") ;;
  WHEN (BV.eq 64 (A "mem" (V "state_ptr" + 5)) 0) (
    "mem"⟦V "state_ptr" + 4⟧ ::= A "mem" (V "state_ptr" + 2))

def flush_pending : Proc :=
  proc ["strm"] ["state_ptr", "len"] flush_pendingBody

def put_short_msbBody : Cmd :=
  CALL "put_byte" [V "state_ptr", BV.lshr 32 (V "value") 8] ;;
  CALL "put_byte" [V "state_ptr", BV.band 32 (V "value") 255]

def put_short_msb : Proc :=
  proc ["state_ptr", "value"] [] put_short_msbBody

def read_bufBody : Cmd :=
  "len" ::= BV.cast 32 (A "mem" (V "strm" + 1)) ;;
  WHEN (BV.ult 32 (V "size_arg") (V "len")) ("len" ::= BV.cast 32 (V "size_arg")) ;;
  WHEN (BV.eq 32 (V "len") 0) (RETURN 0) ;;
  "mem"⟦V "strm" + 1⟧ ::= BV.sub 32 (A "mem" (V "strm" + 1)) (V "len") ;;
  CALL "zmemcpy" [V "buf", A "mem" (V "strm" + 0), V "len"] ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  WHEN (A "mem" (V "state_ptr" + 6) ==? 1) (
    "checksum" ::= CALL "adler32" [A "mem" (V "strm" + 12), V "buf", V "len"] ;;
    "mem"⟦V "strm" + 12⟧ ::= V "checksum") ;;
  "mem"⟦V "strm" + 0⟧ ::= A "mem" (V "strm" + 0) + V "len" ;;
  "mem"⟦V "strm" + 2⟧ ::= BV.add 64 (A "mem" (V "strm" + 2)) (V "len") ;;
  RETURN (V "len")

def read_buf : Proc :=
  proc ["strm", "buf", "size_arg"] ["len", "state_ptr", "checksum"] read_bufBody

def slide_hashBody : Cmd :=
  "wsize" ::= BV.cast 32 (A "mem" (V "state_ptr" + 11)) ;;
  "n" ::= BV.cast 32 (A "mem" (V "state_ptr" + 19)) ;;
  "pointer" ::= A "mem" (V "state_ptr" + 17) + V "n" ;;
  WHILE (!? (BV.eq 32 (V "n") 0)) (
    "pointer" ::= V "pointer" - 1 ;;
    "m" ::= BV.cast 16 (A "mem" (V "pointer")) ;;
    IF (BV.ule 32 (V "wsize") (V "m")) (
      "mem"⟦V "pointer"⟧ ::= BV.sub 16 (V "m") (V "wsize")) (
      "mem"⟦V "pointer"⟧ ::= BV.lit 16 0) ;;
    "n" ::= BV.sub 32 (V "n") 1) ;;
  "n" ::= V "wsize" ;;
  "pointer" ::= A "mem" (V "state_ptr" + 16) + V "n" ;;
  WHILE (!? (BV.eq 32 (V "n") 0)) (
    "pointer" ::= V "pointer" - 1 ;;
    "m" ::= BV.cast 16 (A "mem" (V "pointer")) ;;
    IF (BV.ule 32 (V "wsize") (V "m")) (
      "mem"⟦V "pointer"⟧ ::= BV.sub 16 (V "m") (V "wsize")) (
      "mem"⟦V "pointer"⟧ ::= BV.lit 16 0) ;;
    "n" ::= BV.sub 32 (V "n") 1)

def slide_hash : Proc :=
  proc ["state_ptr"] ["n", "m", "pointer", "wsize"] slide_hashBody

def fill_windowBody : Cmd :=
  ("strm" ::= A "mem" (V "state_ptr" + 0) ;;
   "filling" ::= 1) ;;
  WHILE (V "filling" ==? 1) (
    "more" ::= BV.cast 32 (A "mem" (V "state_ptr" + 15) - A "mem" (V "state_ptr" + 29) - A "mem" (V "state_ptr" + 27)) ;;
    WHEN (BV.ule 32 (BV.add 32 (A "mem" (V "state_ptr" + 11)) (BV.sub 32 (A "mem" (V "state_ptr" + 11)) 262)) (A "mem" (V "state_ptr" + 27))) (
      CALL "zmemcpy" [A "mem" (V "state_ptr" + 14), A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 11), BV.sub 32 (A "mem" (V "state_ptr" + 11)) (V "more")] ;;
      "mem"⟦V "state_ptr" + 28⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 28)) (A "mem" (V "state_ptr" + 11)) ;;
      "mem"⟦V "state_ptr" + 27⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 11)) ;;
      "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 23) - A "mem" (V "state_ptr" + 11) ;;
      WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 2563))) (
        "mem"⟦V "state_ptr" + 2563⟧ ::= A "mem" (V "state_ptr" + 27)) ;;
      CALL "slide_hash" [V "state_ptr"] ;;
      "more" ::= BV.add 32 (V "more") (A "mem" (V "state_ptr" + 11))) ;;
    IF (A "mem" (V "strm" + 1) ==? 0) (
      "filling" ::= 0) (
      "n" ::= CALL "read_buf" [V "strm", A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27) + A "mem" (V "state_ptr" + 29), V "more"] ;;
      "mem"⟦V "state_ptr" + 29⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 29)) (V "n") ;;
      WHEN (BV.ule 32 3 (BV.add 32 (A "mem" (V "state_ptr" + 29)) (A "mem" (V "state_ptr" + 2563)))) (
        "string_index" ::= BV.sub 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 2563)) ;;
        "mem"⟦V "state_ptr" + 18⟧ ::= BV.cast 32 (A "mem" (A "mem" (V "state_ptr" + 14) + V "string_index")) ;;
        "mem"⟦V "state_ptr" + 18⟧ ::= BV.band 32 (BV.xor 32 (BV.shl 32 (A "mem" (V "state_ptr" + 18)) (A "mem" (V "state_ptr" + 22))) (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 14) + V "string_index" + 1)))) (A "mem" (V "state_ptr" + 21)) ;;
        "hashing" ::= 1 ;;
        WHILE (V "hashing" ==? 1 &&? A "mem" (V "state_ptr" + 2563) !=? 0) (
          "mem"⟦V "state_ptr" + 18⟧ ::= BV.band 32 (BV.xor 32 (BV.shl 32 (A "mem" (V "state_ptr" + 18)) (A "mem" (V "state_ptr" + 22))) (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 14) + V "string_index" + 2)))) (A "mem" (V "state_ptr" + 21)) ;;
          "mem"⟦A "mem" (V "state_ptr" + 16) + BV.band 32 (V "string_index") (A "mem" (V "state_ptr" + 13))⟧ ::= BV.cast 16 (A "mem" (A "mem" (V "state_ptr" + 17) + A "mem" (V "state_ptr" + 18))) ;;
          "mem"⟦A "mem" (V "state_ptr" + 17) + A "mem" (V "state_ptr" + 18)⟧ ::= BV.cast 16 (V "string_index") ;;
          "string_index" ::= BV.add 32 (V "string_index") 1 ;;
          "mem"⟦V "state_ptr" + 2563⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 2563)) 1 ;;
          WHEN (BV.ult 32 (BV.add 32 (A "mem" (V "state_ptr" + 29)) (A "mem" (V "state_ptr" + 2563))) 3) (
            "hashing" ::= 0))) ;;
      WHEN (!? (BV.ult 32 (A "mem" (V "state_ptr" + 29)) 262) ||? A "mem" (V "strm" + 1) ==? 0) (
        "filling" ::= 0))) ;;
  WHEN (BV.ult 64 (A "mem" (V "state_ptr" + 2566)) (A "mem" (V "state_ptr" + 15))) (
    "current" ::= BV.add 64 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 29)) ;;
    IF (BV.ult 64 (A "mem" (V "state_ptr" + 2566)) (V "current")) (
      "init_count" ::= BV.sub 64 (A "mem" (V "state_ptr" + 15)) (V "current") ;;
      WHEN (BV.ult 64 258 (V "init_count")) ("init_count" ::= 258) ;;
      CALL "zmemzero" [A "mem" (V "state_ptr" + 14) + V "current", V "init_count"] ;;
      "mem"⟦V "state_ptr" + 2566⟧ ::= BV.add 64 (V "current") (V "init_count")) (
      WHEN (BV.ult 64 (A "mem" (V "state_ptr" + 2566)) (BV.add 64 (V "current") 258)) (
        "init_count" ::= BV.sub 64 (BV.add 64 (V "current") 258) (A "mem" (V "state_ptr" + 2566)) ;;
        WHEN (BV.ult 64 (BV.sub 64 (A "mem" (V "state_ptr" + 15)) (A "mem" (V "state_ptr" + 2566))) (V "init_count")) (
          "init_count" ::= BV.sub 64 (A "mem" (V "state_ptr" + 15)) (A "mem" (V "state_ptr" + 2566))) ;;
        CALL "zmemzero" [A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 2566), V "init_count"] ;;
        "mem"⟦V "state_ptr" + 2566⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 2566)) (V "init_count"))))

def fill_window : Proc :=
  proc ["state_ptr"] ["strm", "more", "n", "string_index", "hashing", "filling", "current", "init_count"] fill_windowBody

def deflateStateCheckBody : Cmd :=
  "bad" ::= 0 ;;
  WHEN (V "strm" ==? 0) ("bad" ::= 1) ;;
  WHEN (V "bad" ==? 0 &&? (A "mem" (V "strm" + 8) ==? 0 ||? A "mem" (V "strm" + 9) ==? 0)) (
    "bad" ::= 1) ;;
  WHEN (V "bad" ==? 0) (
    "state_ptr" ::= A "mem" (V "strm" + 7) ;;
    WHEN (V "state_ptr" ==? 0 ||? A "mem" (V "state_ptr" + 0) !=? V "strm" ||? A "mem" (V "state_ptr" + 1) !=? 42 &&? A "mem" (V "state_ptr" + 1) !=? 113 &&? A "mem" (V "state_ptr" + 1) !=? 666) (
      "bad" ::= 1)) ;;
  RETURN (V "bad")

def deflateStateCheck : Proc :=
  proc ["strm"] ["state_ptr", "bad"] deflateStateCheckBody

def lm_initBody : Cmd :=
  "mem"⟦V "state_ptr" + 15⟧ ::= BV.mul 64 2 (A "mem" (V "state_ptr" + 11)) ;;
  "mem"⟦A "mem" (V "state_ptr" + 17) + A "mem" (V "state_ptr" + 19) - 1⟧ ::= BV.lit 16 0 ;;
  CALL "zmemzero" [A "mem" (V "state_ptr" + 17), BV.sub 32 (A "mem" (V "state_ptr" + 19)) 1] ;;
  "level" ::= A "mem" (V "state_ptr" + 33) ;;
  ("mem"⟦V "state_ptr" + 35⟧ ::= BV.cast 32 (A "mem" (146 + V "level")) ;;
   "mem"⟦V "state_ptr" + 32⟧ ::= BV.cast 32 (A "mem" (156 + V "level")) ;;
   "mem"⟦V "state_ptr" + 36⟧ ::= A "mem" (166 + V "level") ;;
   "mem"⟦V "state_ptr" + 31⟧ ::= BV.cast 32 (A "mem" (176 + V "level"))) ;;
  "mem"⟦V "state_ptr" + 27⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "state_ptr" + 23⟧ ::= 0 ;;
  "mem"⟦V "state_ptr" + 29⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "state_ptr" + 2563⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 2 ;;
  "mem"⟦V "state_ptr" + 30⟧ ::= BV.lit 32 2 ;;
  "mem"⟦V "state_ptr" + 26⟧ ::= 0 ;;
  "mem"⟦V "state_ptr" + 18⟧ ::= BV.lit 32 0

def lm_init : Proc :=
  proc ["state_ptr"] ["level"] lm_initBody

def deflateResetKeepBody : Cmd :=
  "checked" ::= CALL "deflateStateCheck" [V "strm"] ;;
  WHEN (V "checked" !=? 0) (RETURN (Expr.lit (-2))) ;;
  "mem"⟦V "strm" + 2⟧ ::= BV.lit 64 0 ;;
  "mem"⟦V "strm" + 5⟧ ::= BV.lit 64 0 ;;
  "mem"⟦V "strm" + 6⟧ ::= 0 ;;
  "mem"⟦V "strm" + 11⟧ ::= 2 ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  "mem"⟦V "state_ptr" + 5⟧ ::= BV.lit 64 0 ;;
  "mem"⟦V "state_ptr" + 4⟧ ::= A "mem" (V "state_ptr" + 2) ;;
  WHEN (A "mem" (V "state_ptr" + 6) <? 0) (
    "mem"⟦V "state_ptr" + 6⟧ ::= -A "mem" (V "state_ptr" + 6)) ;;
  "mem"⟦V "state_ptr" + 1⟧ ::= 42 ;;
  "checksum" ::= CALL "adler32" [0, 0, 0] ;;
  "mem"⟦V "strm" + 12⟧ ::= V "checksum" ;;
  "mem"⟦V "state_ptr" + 10⟧ ::= -2 ;;
  CALL "tr_init_stored" [V "state_ptr"] ;;
  RETURN 0

def deflateResetKeep : Proc :=
  proc ["strm"] ["checked", "state_ptr", "checksum"] deflateResetKeepBody

def deflateResetBody : Cmd :=
  "ret" ::= CALL "deflateResetKeep" [V "strm"] ;;
  WHEN (V "ret" ==? 0) (
    "state_ptr" ::= A "mem" (V "strm" + 7) ;;
    CALL "lm_init" [V "state_ptr"]) ;;
  RETURN (V "ret")

def deflateReset : Proc :=
  proc ["strm"] ["ret", "state_ptr"] deflateResetBody

def deflateInit2Body : Cmd :=
  (WHEN (V "version" ==? 0 ||? A "mem" (V "version") !=? A "mem" 186 ||? V "stream_size" !=? 14) (
     RETURN (Expr.lit (-6))) ;;
   WHEN (V "strm" ==? 0) (RETURN (Expr.lit (-2))) ;;
   "mem"⟦V "strm" + 6⟧ ::= 0 ;;
   WHEN (A "mem" (V "strm" + 8) ==? 0) (
     "mem"⟦V "strm" + 8⟧ ::= 1 ;;
     "mem"⟦V "strm" + 10⟧ ::= 0) ;;
   WHEN (A "mem" (V "strm" + 9) ==? 0) ("mem"⟦V "strm" + 9⟧ ::= 1)) ;;
  ("level_value" ::= V "level_arg" ;;
   WHEN (V "level_value" ==? (Expr.lit (-1))) ("level_value" ::= 6) ;;
   "wrap_value" ::= 1 ;;
   "window_bits" ::= V "window_bits_arg" ;;
   WHEN (V "window_bits" <? 0) (
     "wrap_value" ::= 0 ;;
     WHEN (V "window_bits" <? -15) (RETURN (Expr.lit (-2))) ;;
     "window_bits" ::= -V "window_bits") ;;
   WHEN (V "mem_level" <? 1 ||? V "mem_level" >? 9 ||? V "method_arg" !=? 8 ||? V "window_bits" <? 8 ||? V "window_bits" >? 15 ||? V "level_value" <? 0 ||? V "level_value" >? 9 ||? V "strategy_arg" <? 0 ||? V "strategy_arg" >? 4 ||? V "window_bits" ==? 8 &&? V "wrap_value" !=? 1) (
     RETURN (Expr.lit (-2))) ;;
   WHEN (V "window_bits" ==? 8) ("window_bits" ::= 9)) ;;
  ("state_ptr" ::= CALL "arena_alloc" [2567] ;;
   WHEN (V "state_ptr" <? 0) (RETURN (Expr.lit (-4))) ;;
   "mem"⟦V "strm" + 7⟧ ::= V "state_ptr" ;;
   "mem"⟦V "state_ptr" + 0⟧ ::= V "strm" ;;
   "mem"⟦V "state_ptr" + 1⟧ ::= 42 ;;
   "mem"⟦V "state_ptr" + 6⟧ ::= V "wrap_value" ;;
   "mem"⟦V "state_ptr" + 7⟧ ::= 0 ;;
   "mem"⟦V "state_ptr" + 12⟧ ::= BV.cast 32 (V "window_bits") ;;
   "mem"⟦V "state_ptr" + 11⟧ ::= BV.shl 32 1 (V "window_bits") ;;
   "mem"⟦V "state_ptr" + 13⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 11)) 1 ;;
   "mem"⟦V "state_ptr" + 20⟧ ::= BV.add 32 (V "mem_level") 7 ;;
   "mem"⟦V "state_ptr" + 19⟧ ::= BV.shl 32 1 (A "mem" (V "state_ptr" + 20)) ;;
   "mem"⟦V "state_ptr" + 21⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 19)) 1 ;;
   "mem"⟦V "state_ptr" + 22⟧ ::= BV.udiv 32 (BV.add 32 (A "mem" (V "state_ptr" + 20)) 2) 3 ;;
   "mem"⟦V "state_ptr" + 2566⟧ ::= BV.lit 64 0 ;;
   "mem"⟦V "state_ptr" + 2557⟧ ::= BV.shl 32 1 (BV.add 32 (V "mem_level") 6)) ;;
  ("window_ptr" ::= CALL "arena_alloc" [BV.mul 32 (A "mem" (V "state_ptr" + 11)) 2] ;;
   "prev_ptr" ::= CALL "arena_alloc" [A "mem" (V "state_ptr" + 11)] ;;
   "head_ptr" ::= CALL "arena_alloc" [A "mem" (V "state_ptr" + 19)] ;;
   "pending_ptr" ::= CALL "arena_alloc" [BV.mul 32 (A "mem" (V "state_ptr" + 2557)) 4] ;;
   WHEN (V "window_ptr" <? 0 ||? V "prev_ptr" <? 0 ||? V "head_ptr" <? 0 ||? V "pending_ptr" <? 0) (
     "mem"⟦V "state_ptr" + 1⟧ ::= 666 ;;
     RETURN (Expr.lit (-4))) ;;
   "mem"⟦V "state_ptr" + 14⟧ ::= V "window_ptr" ;;
   "mem"⟦V "state_ptr" + 16⟧ ::= V "prev_ptr" ;;
   "mem"⟦V "state_ptr" + 17⟧ ::= V "head_ptr" ;;
   "mem"⟦V "state_ptr" + 2⟧ ::= V "pending_ptr" ;;
   "mem"⟦V "state_ptr" + 3⟧ ::= BV.mul 64 (A "mem" (V "state_ptr" + 2557)) 4 ;;
   "mem"⟦V "state_ptr" + 2556⟧ ::= V "pending_ptr" + A "mem" (V "state_ptr" + 2557) ;;
   "mem"⟦V "state_ptr" + 2559⟧ ::= BV.mul 32 (BV.sub 32 (A "mem" (V "state_ptr" + 2557)) 1) 3) ;;
  "mem"⟦V "state_ptr" + 33⟧ ::= V "level_value" ;;
  "mem"⟦V "state_ptr" + 34⟧ ::= V "strategy_arg" ;;
  "mem"⟦V "state_ptr" + 9⟧ ::= BV.cast 8 (V "method_arg") ;;
  "reset_ret" ::= CALL "deflateReset" [V "strm"] ;;
  RETURN (V "reset_ret")

def deflateInit2 : Proc :=
  proc ["strm", "level_arg", "method_arg", "window_bits_arg", "mem_level", "strategy_arg", "version", "stream_size"] ["wrap_value", "level_value", "window_bits", "state_ptr", "window_ptr", "prev_ptr", "head_ptr", "pending_ptr", "reset_ret"] deflateInit2Body

def deflateInitBody : Cmd :=
  "result" ::= CALL "deflateInit2" [V "strm", V "level_arg", 8, 15, 8, 0, V "version", V "stream_size"] ;;
  RETURN (V "result")

def deflateInit : Proc :=
  proc ["strm", "level_arg", "version", "stream_size"] ["result"] deflateInitBody

def deflateEndBody : Cmd :=
  "checked" ::= CALL "deflateStateCheck" [V "strm"] ;;
  WHEN (V "checked" !=? 0) (RETURN (Expr.lit (-2))) ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  "old_status" ::= A "mem" (V "state_ptr" + 1) ;;
  "mem"⟦V "strm" + 7⟧ ::= 0 ;;
  IF (V "old_status" ==? 113) (RETURN (Expr.lit (-3))) (RETURN 0)

def deflateEnd : Proc :=
  proc ["strm"] ["checked", "state_ptr", "old_status"] deflateEndBody

def put_byteBody : Cmd :=
  "mem"⟦A "mem" (V "state_ptr" + 2) + A "mem" (V "state_ptr" + 5)⟧ ::= BV.cast 8 (V "value") ;;
  "mem"⟦V "state_ptr" + 5⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 5)) 1

def put_byte : Proc :=
  proc ["state_ptr", "value"] [] put_byteBody

def put_shortBody : Cmd :=
  CALL "put_byte" [V "state_ptr", BV.band 16 (V "value") 255] ;;
  CALL "put_byte" [V "state_ptr", BV.lshr 16 (BV.cast 16 (V "value")) 8]

def put_short : Proc :=
  proc ["state_ptr", "value"] [] put_shortBody

def send_bitsBody : Cmd :=
  "valid" ::= BV.cast 32 (A "mem" (V "state_ptr" + 2565)) ;;
  IF (BV.ult 32 (BV.sub 32 16 (V "length")) (V "valid")) (
    "mem"⟦V "state_ptr" + 2564⟧ ::= BV.bor 16 (A "mem" (V "state_ptr" + 2564)) (BV.shl 16 (BV.cast 16 (V "value")) (V "valid")) ;;
    CALL "put_short" [V "state_ptr", A "mem" (V "state_ptr" + 2564)] ;;
    "mem"⟦V "state_ptr" + 2564⟧ ::= BV.lshr 16 (BV.cast 16 (V "value")) (BV.sub 32 16 (V "valid")) ;;
    "mem"⟦V "state_ptr" + 2565⟧ ::= BV.add 32 (V "valid") (BV.sub 32 (V "length") 16)) (
    "mem"⟦V "state_ptr" + 2564⟧ ::= BV.bor 16 (A "mem" (V "state_ptr" + 2564)) (BV.shl 16 (BV.cast 16 (V "value")) (V "valid")) ;;
    "mem"⟦V "state_ptr" + 2565⟧ ::= BV.add 32 (V "valid") (V "length"))

def send_bits : Proc :=
  proc ["state_ptr", "value", "length"] ["valid"] send_bitsBody

def bi_windupBody : Cmd :=
  "valid" ::= BV.cast 32 (A "mem" (V "state_ptr" + 2565)) ;;
  IF (BV.ult 32 8 (V "valid")) (
    CALL "put_short" [V "state_ptr", A "mem" (V "state_ptr" + 2564)]) (
    WHEN (BV.ult 32 0 (V "valid")) (
      CALL "put_byte" [V "state_ptr", A "mem" (V "state_ptr" + 2564)])) ;;
  "mem"⟦V "state_ptr" + 2564⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "state_ptr" + 2565⟧ ::= BV.lit 32 0

def bi_windup : Proc :=
  proc ["state_ptr"] ["valid"] bi_windupBody

def tr_flush_bitsBody : Cmd :=
  "valid" ::= BV.cast 32 (A "mem" (V "state_ptr" + 2565)) ;;
  IF (BV.eq 32 (V "valid") 16) (
    CALL "put_short" [V "state_ptr", A "mem" (V "state_ptr" + 2564)] ;;
    "mem"⟦V "state_ptr" + 2564⟧ ::= BV.lit 16 0 ;;
    "mem"⟦V "state_ptr" + 2565⟧ ::= BV.lit 32 0) (
    WHEN (BV.ule 32 8 (V "valid")) (
      CALL "put_byte" [V "state_ptr", A "mem" (V "state_ptr" + 2564)] ;;
      "mem"⟦V "state_ptr" + 2564⟧ ::= BV.lshr 16 (A "mem" (V "state_ptr" + 2564)) 8 ;;
      "mem"⟦V "state_ptr" + 2565⟧ ::= BV.sub 32 (V "valid") 8))

def tr_flush_bits : Proc :=
  proc ["state_ptr"] ["valid"] tr_flush_bitsBody

def tr_stored_blockBody : Cmd :=
  CALL "send_bits" [V "state_ptr", BV.cast 32 (V "last"), 3] ;;
  CALL "bi_windup" [V "state_ptr"] ;;
  CALL "put_short" [V "state_ptr", V "stored_len"] ;;
  CALL "put_short" [V "state_ptr", BV.compl 16 (V "stored_len")] ;;
  WHEN (!? (BV.eq 64 (V "stored_len") 0)) (
    CALL "zmemcpy" [A "mem" (V "state_ptr" + 2) + A "mem" (V "state_ptr" + 5), V "buf", V "stored_len"]) ;;
  "mem"⟦V "state_ptr" + 5⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 5)) (V "stored_len")

def tr_stored_block : Proc :=
  proc ["state_ptr", "buf", "stored_len", "last"] [] tr_stored_blockBody

def init_blockBody : Cmd :=
  ("tree_index" ::= BV.lit 32 0 ;;
   WHILE (BV.ult 32 (V "tree_index") 286) (
     "mem"⟦V "state_ptr" + 37 + V "tree_index" * 2⟧ ::= BV.lit 16 0 ;;
     "tree_index" ::= BV.add 32 (V "tree_index") 1)) ;;
  ("tree_index" ::= BV.lit 32 0 ;;
   WHILE (BV.ult 32 (V "tree_index") 30) (
     "mem"⟦V "state_ptr" + 1183 + V "tree_index" * 2⟧ ::= BV.lit 16 0 ;;
     "tree_index" ::= BV.add 32 (V "tree_index") 1)) ;;
  ("tree_index" ::= BV.lit 32 0 ;;
   WHILE (BV.ult 32 (V "tree_index") 19) (
     "mem"⟦V "state_ptr" + 1305 + V "tree_index" * 2⟧ ::= BV.lit 16 0 ;;
     "tree_index" ::= BV.add 32 (V "tree_index") 1)) ;;
  "mem"⟦V "state_ptr" + 37 + 512⟧ ::= BV.lit 16 1 ;;
  "mem"⟦V "state_ptr" + 2560⟧ ::= BV.lit 64 0 ;;
  "mem"⟦V "state_ptr" + 2561⟧ ::= BV.lit 64 0 ;;
  "mem"⟦V "state_ptr" + 2558⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "state_ptr" + 2562⟧ ::= BV.lit 32 0

def init_block : Proc :=
  proc ["state_ptr"] ["tree_index"] init_blockBody

def tr_init_storedBody : Cmd :=
  "mem"⟦V "state_ptr" + 2564⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "state_ptr" + 2565⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "state_ptr" + 1383⟧ ::= V "state_ptr" + 37 ;;
  "mem"⟦V "state_ptr" + 1386⟧ ::= V "state_ptr" + 1183 ;;
  "mem"⟦V "state_ptr" + 1389⟧ ::= V "state_ptr" + 1305 ;;
  CALL "init_block" [V "state_ptr"]

def tr_init_stored : Proc :=
  proc ["state_ptr"] [] tr_init_storedBody

def zmemcpyBody : Cmd :=
  WHEN (BV.eq 32 (V "len") 0) RET ;;
  WHILE BExpr.tt (
    "mem"⟦V "dest"⟧ ::= BV.cast 8 (A "mem" (V "source")) ;;
    "dest" ::= V "dest" + 1 ;;
    "source" ::= V "source" + 1 ;;
    "len" ::= BV.sub 32 (V "len") 1 ;;
    WHEN (BV.eq 32 (V "len") 0) RET)

def zmemcpy : Proc :=
  proc ["dest", "source", "len"] [] zmemcpyBody

def zmemcmpBody : Cmd :=
  "j" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "j") (V "len")) (
    IF (BV.eq 8 (A "mem" (V "s1" + V "j")) (A "mem" (V "s2" + V "j"))) (
      "j" ::= BV.add 32 (V "j") 1) (
      IF (BV.ult 8 (A "mem" (V "s1" + V "j")) (A "mem" (V "s2" + V "j"))) (
        RETURN (-1)) (
        RETURN 1))) ;;
  RETURN 0

def zmemcmp : Proc :=
  proc ["s1", "s2", "len"] ["j"] zmemcmpBody

def zmemzeroBody : Cmd :=
  WHEN (BV.eq 32 (V "len") 0) RET ;;
  WHILE BExpr.tt (
    "mem"⟦V "dest"⟧ ::= BV.lit 8 0 ;;
    "dest" ::= V "dest" + 1 ;;
    "len" ::= BV.sub 32 (V "len") 1 ;;
    WHEN (BV.eq 32 (V "len") 0) RET)

def zmemzero : Proc :=
  proc ["dest", "len"] [] zmemzeroBody

def adler32_zBody : Cmd :=
  "sum2" ::= BV.band 64 (BV.lshr 64 (V "adler") 16) (BV.lit 64 65535) ;;
  "adler" ::= BV.band 64 (V "adler") (BV.lit 64 65535) ;;
  WHEN (BV.eq 64 (V "len") 1) (
    "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf"))) ;;
    WHEN (!? (BV.ult 64 (V "adler") 65521)) ("adler" ::= BV.sub 64 (V "adler") 65521) ;;
    "sum2" ::= BV.add 64 (V "sum2") (V "adler") ;;
    WHEN (!? (BV.ult 64 (V "sum2") 65521)) ("sum2" ::= BV.sub 64 (V "sum2") 65521) ;;
    RETURN (BV.bor 64 (V "adler") (BV.shl 64 (V "sum2") 16))) ;;
  WHEN (V "buf" ==? 0) (RETURN (BV.lit 64 1)) ;;
  WHEN (BV.ult 64 (V "len") 16) (
    WHILE (!? (BV.eq 64 (V "len") 0)) (
      "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf"))) ;;
      "sum2" ::= BV.add 64 (V "sum2") (V "adler") ;;
      "buf" ::= V "buf" + 1 ;;
      "len" ::= BV.sub 64 (V "len") 1) ;;
    WHEN (!? (BV.ult 64 (V "adler") 65521)) ("adler" ::= BV.sub 64 (V "adler") 65521) ;;
    "sum2" ::= BV.urem 64 (V "sum2") 65521 ;;
    RETURN (BV.bor 64 (V "adler") (BV.shl 64 (V "sum2") 16))) ;;
  (WHILE (BV.ule 64 5552 (V "len")) (
     "len" ::= BV.sub 64 (V "len") 5552 ;;
     "n" ::= BV.lit 32 347 ;;
     WHILE (!? (BV.eq 32 (V "n") 0)) (
       ((((("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 0))) ;;
            "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
           "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 1))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 2))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 3))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         (("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 4))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 5))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 6))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 7))) ;;
         "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
        ((("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 8))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 9))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 10))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 11))) ;;
         "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
        (("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 12))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 13))) ;;
         "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
        ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 14))) ;;
         "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
        "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 15))) ;;
        "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
       "buf" ::= V "buf" + 16 ;;
       "n" ::= BV.sub 32 (V "n") 1) ;;
     "adler" ::= BV.urem 64 (V "adler") 65521 ;;
     "sum2" ::= BV.urem 64 (V "sum2") 65521) ;;
   WHEN (!? (BV.eq 64 (V "len") 0)) (
     (WHILE (BV.ule 64 16 (V "len")) (
        "len" ::= BV.sub 64 (V "len") 16 ;;
        ((((("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 0))) ;;
             "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
            "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 1))) ;;
            "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
           ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 2))) ;;
            "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
           "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 3))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          (("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 4))) ;;
            "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
           "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 5))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 6))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 7))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         ((("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 8))) ;;
            "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
           "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 9))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 10))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 11))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         (("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 12))) ;;
           "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
          "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 13))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         ("adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 14))) ;;
          "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
         "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf" + 15))) ;;
         "sum2" ::= BV.add 64 (V "sum2") (V "adler")) ;;
        "buf" ::= V "buf" + 16) ;;
      WHILE (!? (BV.eq 64 (V "len") 0)) (
        "adler" ::= BV.add 64 (V "adler") (BV.cast 8 (A "mem" (V "buf"))) ;;
        "sum2" ::= BV.add 64 (V "sum2") (V "adler") ;;
        "buf" ::= V "buf" + 1 ;;
        "len" ::= BV.sub 64 (V "len") 1)) ;;
     "adler" ::= BV.urem 64 (V "adler") 65521 ;;
     "sum2" ::= BV.urem 64 (V "sum2") 65521)) ;;
  RETURN (BV.bor 64 (V "adler") (BV.shl 64 (V "sum2") 16))

def adler32_z : Proc :=
  proc ["adler", "buf", "len"] ["sum2", "n"] adler32_zBody

def adler32Body : Cmd :=
  "value" ::= CALL "adler32_z" [V "adler", V "buf", BV.cast 64 (V "len")] ;;
  RETURN (V "value")

def adler32 : Proc :=
  proc ["adler", "buf", "len"] ["value"] adler32Body

def tr_flush_blockBody : Cmd :=
  IF (A "mem" (V "state_ptr" + 33) >? 0) (
    (CALL "build_tree" [V "state_ptr", V "state_ptr" + 37, V "state_ptr" + 1383, 286, 257, 15, 1, 1] ;;
     CALL "build_tree" [V "state_ptr", V "state_ptr" + 1183, V "state_ptr" + 1386, 30, 0, 15, 2, 1] ;;
     "max_blindex" ::= CALL "build_bl_tree" [V "state_ptr"] ;;
     "opt_lenb" ::= BV.lshr 64 (BV.add 64 (A "mem" (V "state_ptr" + 2560)) 10) 3 ;;
     "static_lenb" ::= BV.lshr 64 (BV.add 64 (A "mem" (V "state_ptr" + 2561)) 10) 3 ;;
     WHEN (BV.ule 64 (V "static_lenb") (V "opt_lenb") ||? A "mem" (V "state_ptr" + 34) ==? 4) (
       "opt_lenb" ::= V "static_lenb")) ;;
    IF (BV.ule 64 (BV.add 64 (V "stored_len") 4) (V "opt_lenb") &&? V "buf" !=? 0) (
      CALL "tr_stored_block" [V "state_ptr", V "buf", V "stored_len", V "last"]) (
      IF (BV.eq 64 (V "static_lenb") (V "opt_lenb")) (
        CALL "send_bits" [V "state_ptr", BV.add 32 2 (V "last"), 3] ;;
        CALL "compress_fixed_block" [V "state_ptr"]) (
        CALL "send_bits" [V "state_ptr", BV.add 32 4 (V "last"), 3] ;;
        CALL "send_all_trees" [V "state_ptr", A "mem" (V "state_ptr" + 1383 + 1) + 1, A "mem" (V "state_ptr" + 1386 + 1) + 1, V "max_blindex" + 1] ;;
        CALL "compress_dynamic_block" [V "state_ptr", V "state_ptr" + 37, V "state_ptr" + 1183])) ;;
    CALL "init_block" [V "state_ptr"] ;;
    WHEN (V "last" !=? 0) (CALL "bi_windup" [V "state_ptr"])) (
    CALL "tr_stored_block" [V "state_ptr", V "buf", V "stored_len", V "last"] ;;
    CALL "init_block" [V "state_ptr"] ;;
    WHEN (V "last" !=? 0) (CALL "bi_windup" [V "state_ptr"]))

def tr_flush_block : Proc :=
  proc ["state_ptr", "buf", "stored_len", "last"] ["max_blindex", "opt_lenb", "static_lenb"] tr_flush_blockBody

def scan_treeBody : Cmd :=
  ("prevlen" ::= -1 ;;
   "nextlen" ::= BV.cast 16 (A "mem" (V "tree" + 0 * 2 + 1)) ;;
   "count" ::= 0 ;;
   "max_count" ::= 7 ;;
   "min_count" ::= 4 ;;
   WHEN (V "nextlen" ==? 0) (
     "max_count" ::= 138 ;;
     "min_count" ::= 3) ;;
   "mem"⟦V "tree" + (V "max_code" + 1) * 2 + 1⟧ ::= BV.lit 16 65535 ;;
   "n" ::= 0) ;;
  WHILE (V "n" <=? V "max_code") (
    "curlen" ::= V "nextlen" ;;
    "nextlen" ::= BV.cast 16 (A "mem" (V "tree" + (V "n" + 1) * 2 + 1)) ;;
    "count" ::= V "count" + 1 ;;
    WHEN (!? (V "count" <? V "max_count" &&? V "curlen" ==? V "nextlen")) (
      IF (V "count" <? V "min_count") (
        "frequency_addr" ::= V "state_ptr" + 1305 + V "curlen" * 2 ;;
        "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) (V "count")) (
        IF (V "curlen" !=? 0) (
          WHEN (V "curlen" !=? V "prevlen") (
            "frequency_addr" ::= V "state_ptr" + 1305 + V "curlen" * 2 ;;
            "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) 1) ;;
          "frequency_addr" ::= V "state_ptr" + 1305 + 16 * 2 ;;
          "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) 1) (
          IF (V "count" <=? 10) (
            "frequency_addr" ::= V "state_ptr" + 1305 + 17 * 2 ;;
            "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) 1) (
            "frequency_addr" ::= V "state_ptr" + 1305 + 18 * 2 ;;
            "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) 1))) ;;
      "count" ::= 0 ;;
      "prevlen" ::= V "curlen" ;;
      IF (V "nextlen" ==? 0) (
        "max_count" ::= 138 ;;
        "min_count" ::= 3) (
        IF (V "curlen" ==? V "nextlen") (
          "max_count" ::= 6 ;;
          "min_count" ::= 3) (
          "max_count" ::= 7 ;;
          "min_count" ::= 4))) ;;
    "n" ::= V "n" + 1)

def scan_tree : Proc :=
  proc ["state_ptr", "tree", "max_code"] ["n", "prevlen", "curlen", "nextlen", "count", "max_count", "min_count", "frequency_addr"] scan_treeBody

def send_codeBody : Cmd :=
  CALL "send_bits" [V "state_ptr", A "mem" (V "tree" + V "symbol" * 2 + 0), A "mem" (V "tree" + V "symbol" * 2 + 1)]

def send_code : Proc :=
  proc ["state_ptr", "symbol", "tree"] [] send_codeBody

def send_treeBody : Cmd :=
  ("prevlen" ::= -1 ;;
   "nextlen" ::= BV.cast 16 (A "mem" (V "tree" + 0 * 2 + 1)) ;;
   "count" ::= 0 ;;
   "max_count" ::= 7 ;;
   "min_count" ::= 4 ;;
   WHEN (V "nextlen" ==? 0) (
     "max_count" ::= 138 ;;
     "min_count" ::= 3) ;;
   "n" ::= 0) ;;
  WHILE (V "n" <=? V "max_code") (
    "curlen" ::= V "nextlen" ;;
    "nextlen" ::= BV.cast 16 (A "mem" (V "tree" + (V "n" + 1) * 2 + 1)) ;;
    "count" ::= V "count" + 1 ;;
    WHEN (!? (V "count" <? V "max_count" &&? V "curlen" ==? V "nextlen")) (
      IF (V "count" <? V "min_count") (
        WHILE (V "count" !=? 0) (
          CALL "send_code" [V "state_ptr", V "curlen", V "state_ptr" + 1305] ;;
          "count" ::= V "count" - 1)) (
        IF (V "curlen" !=? 0) (
          WHEN (V "curlen" !=? V "prevlen") (
            CALL "send_code" [V "state_ptr", V "curlen", V "state_ptr" + 1305] ;;
            "count" ::= V "count" - 1) ;;
          CALL "send_code" [V "state_ptr", 16, V "state_ptr" + 1305] ;;
          CALL "send_bits" [V "state_ptr", V "count" - 3, 2]) (
          IF (V "count" <=? 10) (
            CALL "send_code" [V "state_ptr", 17, V "state_ptr" + 1305] ;;
            CALL "send_bits" [V "state_ptr", V "count" - 3, 3]) (
            CALL "send_code" [V "state_ptr", 18, V "state_ptr" + 1305] ;;
            CALL "send_bits" [V "state_ptr", V "count" - 11, 7]))) ;;
      "count" ::= 0 ;;
      "prevlen" ::= V "curlen" ;;
      IF (V "nextlen" ==? 0) (
        "max_count" ::= 138 ;;
        "min_count" ::= 3) (
        IF (V "curlen" ==? V "nextlen") (
          "max_count" ::= 6 ;;
          "min_count" ::= 3) (
          "max_count" ::= 7 ;;
          "min_count" ::= 4))) ;;
    "n" ::= V "n" + 1)

def send_tree : Proc :=
  proc ["state_ptr", "tree", "max_code"] ["n", "prevlen", "curlen", "nextlen", "count", "max_count", "min_count"] send_treeBody

def build_bl_treeBody : Cmd :=
  CALL "scan_tree" [V "state_ptr", V "state_ptr" + 37, A "mem" (V "state_ptr" + 1383 + 1)] ;;
  CALL "scan_tree" [V "state_ptr", V "state_ptr" + 1183, A "mem" (V "state_ptr" + 1386 + 1)] ;;
  CALL "build_tree" [V "state_ptr", V "state_ptr" + 1305, V "state_ptr" + 1389, 19, 0, 7, 0, 0] ;;
  "max_blindex" ::= 18 ;;
  "scanning" ::= 1 ;;
  WHILE (V "scanning" ==? 1 &&? V "max_blindex" >=? 3) (
    "symbol" ::= A "mem" (127 + V "max_blindex") ;;
    IF (A "mem" (V "state_ptr" + 1305 + V "symbol" * 2 + 1) !=? 0) (
      "scanning" ::= 0) (
      "max_blindex" ::= V "max_blindex" - 1)) ;;
  "mem"⟦V "state_ptr" + 2560⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 2560)) (3 * (V "max_blindex" + 1) + 14) ;;
  RETURN (V "max_blindex")

def build_bl_tree : Proc :=
  proc ["state_ptr"] ["max_blindex", "symbol", "scanning"] build_bl_treeBody

def send_all_treesBody : Cmd :=
  CALL "send_bits" [V "state_ptr", V "lcodes" - 257, 5] ;;
  CALL "send_bits" [V "state_ptr", V "dcodes" - 1, 5] ;;
  CALL "send_bits" [V "state_ptr", V "blcodes" - 4, 4] ;;
  "rank" ::= 0 ;;
  WHILE (V "rank" <? V "blcodes") (
    "symbol" ::= A "mem" (127 + V "rank") ;;
    CALL "send_bits" [V "state_ptr", A "mem" (V "state_ptr" + 1305 + V "symbol" * 2 + 1), 3] ;;
    "rank" ::= V "rank" + 1) ;;
  CALL "send_tree" [V "state_ptr", V "state_ptr" + 37, V "lcodes" - 1] ;;
  CALL "send_tree" [V "state_ptr", V "state_ptr" + 1183, V "dcodes" - 1]

def send_all_trees : Proc :=
  proc ["state_ptr", "lcodes", "dcodes", "blcodes"] ["rank", "symbol"] send_all_treesBody

def compress_dynamic_blockBody : Cmd :=
  "symbol_index" ::= 0 ;;
  WHILE (A "mem" (V "state_ptr" + 2558) >? V "symbol_index") (
    "distance" ::= BV.add 32 (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 2556) + V "symbol_index"))) (BV.shl 32 (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 2556) + V "symbol_index" + 1))) 8) ;;
    "literal" ::= BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 2556) + V "symbol_index" + 2)) ;;
    "symbol_index" ::= V "symbol_index" + 3 ;;
    IF (V "distance" ==? 0) (
      CALL "send_code" [V "state_ptr", V "literal", V "ltree"]) (
      ("length_code" ::= CALL "length_code" [V "literal"] ;;
       CALL "send_code" [V "state_ptr", V "length_code" + 257, V "ltree"] ;;
       "extra" ::= CALL "length_extra" [V "length_code"] ;;
       WHEN (V "extra" !=? 0) (
         "base" ::= CALL "length_base" [V "length_code"] ;;
         CALL "send_bits" [V "state_ptr", V "literal" - V "base", V "extra"])) ;;
      "distance" ::= BV.sub 32 (V "distance") 1 ;;
      "distance_code" ::= CALL "distance_code" [V "distance"] ;;
      CALL "send_code" [V "state_ptr", V "distance_code", V "dtree"] ;;
      "extra" ::= CALL "distance_extra" [V "distance_code"] ;;
      WHEN (V "extra" !=? 0) (
        "base" ::= CALL "distance_base" [V "distance_code"] ;;
        CALL "send_bits" [V "state_ptr", V "distance" - V "base", V "extra"]))) ;;
  CALL "send_code" [V "state_ptr", 256, V "ltree"]

def compress_dynamic_block : Proc :=
  proc ["state_ptr", "ltree", "dtree"] ["symbol_index", "distance", "literal", "length_code", "distance_code", "extra", "base"] compress_dynamic_blockBody

def pqdownheapBody : Cmd :=
  ("k" ::= V "k_arg" ;;
   "v" ::= A "mem" (V "state_ptr" + 1408 + V "k") ;;
   "j" ::= BV.shl 32 (V "k") 1 ;;
   "moving" ::= 1) ;;
  WHILE (V "moving" ==? 1 &&? BV.ule 32 (V "j") (A "mem" (V "state_ptr" + 1981))) (
    "left_node" ::= A "mem" (V "state_ptr" + 1408 + V "j") ;;
    WHEN (BV.ult 32 (V "j") (A "mem" (V "state_ptr" + 1981))) (
      "right_node" ::= A "mem" (V "state_ptr" + 1408 + BV.add 32 (V "j") 1) ;;
      WHEN (BV.ult 16 (A "mem" (V "tree" + V "right_node" * 2 + 0)) (A "mem" (V "tree" + V "left_node" * 2 + 0)) ||? BV.eq 16 (A "mem" (V "tree" + V "right_node" * 2 + 0)) (A "mem" (V "tree" + V "left_node" * 2 + 0)) &&? BV.ule 8 (A "mem" (V "state_ptr" + 1983 + V "right_node")) (A "mem" (V "state_ptr" + 1983 + V "left_node"))) (
        "j" ::= BV.add 32 (V "j") 1 ;;
        "left_node" ::= V "right_node")) ;;
    IF (BV.ult 16 (A "mem" (V "tree" + V "v" * 2 + 0)) (A "mem" (V "tree" + V "left_node" * 2 + 0)) ||? BV.eq 16 (A "mem" (V "tree" + V "v" * 2 + 0)) (A "mem" (V "tree" + V "left_node" * 2 + 0)) &&? BV.ule 8 (A "mem" (V "state_ptr" + 1983 + V "v")) (A "mem" (V "state_ptr" + 1983 + V "left_node"))) (
      "moving" ::= 0) (
      "mem"⟦V "state_ptr" + 1408 + V "k"⟧ ::= V "left_node" ;;
      "k" ::= V "j" ;;
      "j" ::= BV.shl 32 (V "j") 1)) ;;
  "mem"⟦V "state_ptr" + 1408 + V "k"⟧ ::= V "v"

def pqdownheap : Proc :=
  proc ["state_ptr", "tree", "k_arg"] ["k", "v", "j", "left_node", "right_node", "moving"] pqdownheapBody

def gen_codesBody : Cmd :=
  ("arena_mark" ::= G "heap_top" ;;
   "next_code" ::= CALL "arena_alloc" [16] ;;
   WHEN (V "next_code" <? 0) FAIL ;;
   "mem"⟦V "next_code"⟧ ::= BV.lit 16 0 ;;
   "code" ::= BV.lit 32 0 ;;
   "bits" ::= BV.lit 32 1) ;;
  WHILE (BV.ule 32 (V "bits") 15) (
    "code" ::= BV.shl 32 (BV.add 32 (V "code") (BV.cast 16 (A "mem" (V "bl_count" + V "bits" - 1)))) 1 ;;
    "mem"⟦V "next_code" + V "bits"⟧ ::= BV.cast 16 (V "code") ;;
    "bits" ::= BV.add 32 (V "bits") 1) ;;
  "n" ::= BV.lit 32 0 ;;
  WHILE (BV.ule 32 (V "n") (V "max_code")) (
    "len" ::= BV.cast 16 (A "mem" (V "tree" + V "n" * 2 + 1)) ;;
    WHEN (!? (BV.eq 16 (V "len") 0)) (
      "next" ::= BV.cast 16 (A "mem" (V "next_code" + V "len")) ;;
      "reversed" ::= CALL "bi_reverse" [V "next", V "len"] ;;
      "mem"⟦V "tree" + V "n" * 2 + 0⟧ ::= BV.cast 16 (V "reversed") ;;
      "mem"⟦V "next_code" + V "len"⟧ ::= BV.add 16 (V "next") 1) ;;
    "n" ::= BV.add 32 (V "n") 1) ;;
  G "heap_top" ::= V "arena_mark"

def gen_codes : Proc :=
  proc ["tree", "max_code", "bl_count"] ["arena_mark", "next_code", "bits", "code", "n", "len", "next", "reversed"] gen_codesBody

def gen_bitlenBody : Cmd :=
  ("bits" ::= BV.lit 32 0 ;;
   WHILE (BV.ule 32 (V "bits") 15) (
     "mem"⟦V "state_ptr" + 1392 + V "bits"⟧ ::= BV.lit 16 0 ;;
     "bits" ::= BV.add 32 (V "bits") 1) ;;
   "overflow" ::= 0) ;;
  (("root_node" ::= A "mem" (V "state_ptr" + 1408 + A "mem" (V "state_ptr" + 1982)) ;;
    "mem"⟦V "tree" + V "root_node" * 2 + 1⟧ ::= BV.lit 16 0 ;;
    "h" ::= BV.add 32 (A "mem" (V "state_ptr" + 1982)) 1) ;;
   WHILE (BV.ult 32 (V "h") 573) (
     "n" ::= A "mem" (V "state_ptr" + 1408 + V "h") ;;
     "parent" ::= BV.cast 16 (A "mem" (V "tree" + V "n" * 2 + 1)) ;;
     "bits" ::= BV.add 32 (A "mem" (V "tree" + V "parent" * 2 + 1)) 1 ;;
     WHEN (V "max_length" <? V "bits") (
       "bits" ::= V "max_length" ;;
       "overflow" ::= V "overflow" + 1) ;;
     "mem"⟦V "tree" + V "n" * 2 + 1⟧ ::= BV.cast 16 (V "bits") ;;
     WHEN (V "n" <=? V "max_code") (
       "mem"⟦V "state_ptr" + 1392 + V "bits"⟧ ::= BV.add 16 (A "mem" (V "state_ptr" + 1392 + V "bits")) 1 ;;
       ("xbits" ::= 0 ;;
        WHEN (V "extra_base" <=? V "n") (
          "extra_index" ::= V "n" - V "extra_base" ;;
          IF (V "kind" ==? 1) (
            "xbits" ::= CALL "length_extra" [V "extra_index"]) (
            IF (V "kind" ==? 2) (
              "xbits" ::= CALL "distance_extra" [V "extra_index"]) (
              IF (V "extra_index" ==? 16) (
                "xbits" ::= 2) (
                IF (V "extra_index" ==? 17) (
                  "xbits" ::= 3) (
                  WHEN (V "extra_index" ==? 18) ("xbits" ::= 7))))))) ;;
       "frequency" ::= BV.cast 16 (A "mem" (V "tree" + V "n" * 2 + 0)) ;;
       "mem"⟦V "state_ptr" + 2560⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 2560)) (BV.mul 64 (V "frequency") (V "bits" + V "xbits")) ;;
       WHEN (V "has_static" !=? 0) (
         IF (V "kind" ==? 1) (
           "static_bits" ::= CALL "static_literal_bits" [V "n"]) (
           "static_bits" ::= 5) ;;
         "mem"⟦V "state_ptr" + 2561⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 2561)) (BV.mul 64 (V "frequency") (V "static_bits" + V "xbits")))) ;;
     "h" ::= BV.add 32 (V "h") 1)) ;;
  WHEN (V "overflow" ==? 0) RET ;;
  WHILE (V "overflow" >? 0) (
    "bits" ::= V "max_length" - 1 ;;
    WHILE (A "mem" (V "state_ptr" + 1392 + V "bits") ==? 0) ("bits" ::= V "bits" - 1) ;;
    "mem"⟦V "state_ptr" + 1392 + V "bits"⟧ ::= BV.sub 16 (A "mem" (V "state_ptr" + 1392 + V "bits")) 1 ;;
    "mem"⟦V "state_ptr" + 1392 + V "bits" + 1⟧ ::= BV.add 16 (A "mem" (V "state_ptr" + 1392 + V "bits" + 1)) 2 ;;
    "mem"⟦V "state_ptr" + 1392 + V "max_length"⟧ ::= BV.sub 16 (A "mem" (V "state_ptr" + 1392 + V "max_length")) 1 ;;
    "overflow" ::= V "overflow" - 2) ;;
  "bits" ::= V "max_length" ;;
  WHILE (V "bits" !=? 0) (
    "remaining" ::= BV.cast 16 (A "mem" (V "state_ptr" + 1392 + V "bits")) ;;
    WHILE (V "remaining" !=? 0) (
      "h" ::= V "h" - 1 ;;
      "m" ::= A "mem" (V "state_ptr" + 1408 + V "h") ;;
      WHEN (V "m" <=? V "max_code") (
        "old_bits" ::= BV.cast 16 (A "mem" (V "tree" + V "m" * 2 + 1)) ;;
        WHEN (!? (BV.eq 16 (V "old_bits") (V "bits"))) (
          "mem"⟦V "state_ptr" + 2560⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 2560)) ((V "bits" - V "old_bits") * A "mem" (V "tree" + V "m" * 2 + 0)) ;;
          "mem"⟦V "tree" + V "m" * 2 + 1⟧ ::= BV.cast 16 (V "bits")) ;;
        "remaining" ::= BV.sub 16 (V "remaining") 1)) ;;
    "bits" ::= V "bits" - 1)

def gen_bitlen : Proc :=
  proc ["state_ptr", "tree", "max_code", "extra_base", "max_length", "kind", "has_static"] ["bits", "overflow", "root_node", "h", "n", "m", "parent", "xbits", "extra_index", "frequency", "static_bits", "remaining", "old_bits"] gen_bitlenBody

def build_treeBody : Cmd :=
  ((("mem"⟦V "state_ptr" + 1981⟧ ::= 0 ;;
     "mem"⟦V "state_ptr" + 1982⟧ ::= 573 ;;
     "max_code_value" ::= -1 ;;
     "n" ::= 0) ;;
    WHILE (V "n" <? V "elems") (
      IF (!? (BV.eq 16 (A "mem" (V "tree" + V "n" * 2 + 0)) 0)) (
        "mem"⟦V "state_ptr" + 1981⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 1981)) 1 ;;
        "mem"⟦V "state_ptr" + 1408 + A "mem" (V "state_ptr" + 1981)⟧ ::= V "n" ;;
        "max_code_value" ::= V "n" ;;
        "mem"⟦V "state_ptr" + 1983 + V "n"⟧ ::= BV.lit 8 0) (
        "mem"⟦V "tree" + V "n" * 2 + 1⟧ ::= BV.lit 16 0) ;;
      "n" ::= V "n" + 1)) ;;
   WHILE (A "mem" (V "state_ptr" + 1981) <? 2) (
     IF (V "max_code_value" <? 2) (
       "max_code_value" ::= V "max_code_value" + 1 ;;
       "node" ::= V "max_code_value") (
       "node" ::= 0) ;;
     "mem"⟦V "state_ptr" + 1981⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 1981)) 1 ;;
     "mem"⟦V "state_ptr" + 1408 + A "mem" (V "state_ptr" + 1981)⟧ ::= V "node" ;;
     "mem"⟦V "tree" + V "node" * 2 + 0⟧ ::= BV.lit 16 1 ;;
     "mem"⟦V "state_ptr" + 1983 + V "node"⟧ ::= BV.lit 8 0 ;;
     "mem"⟦V "state_ptr" + 2560⟧ ::= A "mem" (V "state_ptr" + 2560) - 1 ;;
     WHEN (V "has_static" !=? 0) (
       "n" ::= V "node" ;;
       IF (V "kind" ==? 1) (
         "static_bits" ::= CALL "static_literal_bits" [V "n"]) (
         "static_bits" ::= 5) ;;
       "mem"⟦V "state_ptr" + 2561⟧ ::= A "mem" (V "state_ptr" + 2561) - V "static_bits")) ;;
   "mem"⟦V "desc" + 1⟧ ::= V "max_code_value") ;;
  ("n" ::= BV.udiv 32 (A "mem" (V "state_ptr" + 1981)) 2 ;;
   WHILE (V "n" >=? 1) (
     CALL "pqdownheap" [V "state_ptr", V "tree", V "n"] ;;
     "n" ::= V "n" - 1)) ;;
  ("node" ::= V "elems" ;;
   WHILE (A "mem" (V "state_ptr" + 1981) >=? 2) (
     ("small" ::= A "mem" (V "state_ptr" + 1408 + 1) ;;
      "mem"⟦V "state_ptr" + 1408 + 1⟧ ::= A "mem" (V "state_ptr" + 1408 + A "mem" (V "state_ptr" + 1981)) ;;
      "mem"⟦V "state_ptr" + 1981⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 1981)) 1 ;;
      CALL "pqdownheap" [V "state_ptr", V "tree", 1]) ;;
     "n" ::= V "small" ;;
     "m" ::= A "mem" (V "state_ptr" + 1408 + 1) ;;
     "mem"⟦V "state_ptr" + 1982⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 1982)) 1 ;;
     "mem"⟦V "state_ptr" + 1408 + A "mem" (V "state_ptr" + 1982)⟧ ::= V "n" ;;
     "mem"⟦V "state_ptr" + 1982⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 1982)) 1 ;;
     "mem"⟦V "state_ptr" + 1408 + A "mem" (V "state_ptr" + 1982)⟧ ::= V "m" ;;
     "mem"⟦V "tree" + V "node" * 2 + 0⟧ ::= BV.add 16 (A "mem" (V "tree" + V "n" * 2 + 0)) (A "mem" (V "tree" + V "m" * 2 + 0)) ;;
     IF (BV.ule 8 (A "mem" (V "state_ptr" + 1983 + V "m")) (A "mem" (V "state_ptr" + 1983 + V "n"))) (
       "max_depth" ::= A "mem" (V "state_ptr" + 1983 + V "n")) (
       "max_depth" ::= A "mem" (V "state_ptr" + 1983 + V "m")) ;;
     "mem"⟦V "state_ptr" + 1983 + V "node"⟧ ::= BV.add 8 (V "max_depth") 1 ;;
     "mem"⟦V "tree" + V "n" * 2 + 1⟧ ::= BV.cast 16 (V "node") ;;
     "mem"⟦V "tree" + V "m" * 2 + 1⟧ ::= BV.cast 16 (V "node") ;;
     "mem"⟦V "state_ptr" + 1408 + 1⟧ ::= V "node" ;;
     "node" ::= V "node" + 1 ;;
     CALL "pqdownheap" [V "state_ptr", V "tree", 1]) ;;
   "mem"⟦V "state_ptr" + 1982⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 1982)) 1 ;;
   "mem"⟦V "state_ptr" + 1408 + A "mem" (V "state_ptr" + 1982)⟧ ::= A "mem" (V "state_ptr" + 1408 + 1)) ;;
  CALL "gen_bitlen" [V "state_ptr", V "tree", V "max_code_value", V "extra_base", V "max_length", V "kind", V "has_static"] ;;
  CALL "gen_codes" [V "tree", V "max_code_value", V "state_ptr" + 1392]

def build_tree : Proc :=
  proc ["state_ptr", "tree", "desc", "elems", "extra_base", "max_length", "kind", "has_static"] ["n", "m", "node", "small", "max_code_value", "max_depth", "static_bits"] build_treeBody

def bi_reverseBody : Cmd :=
  ("code" ::= BV.cast 32 (V "code_arg") ;;
   "remaining" ::= BV.cast 32 (V "len_arg") ;;
   "result" ::= BV.lit 32 0) ;;
  WHILE (!? (BV.eq 32 (V "remaining") 0)) (
    "result" ::= BV.bor 32 (V "result") (BV.band 32 (V "code") 1) ;;
    "code" ::= BV.lshr 32 (V "code") 1 ;;
    "result" ::= BV.shl 32 (V "result") 1 ;;
    "remaining" ::= BV.sub 32 (V "remaining") 1) ;;
  RETURN (BV.lshr 32 (V "result") 1)

def bi_reverse : Proc :=
  proc ["code_arg", "len_arg"] ["code", "remaining", "result"] bi_reverseBody

def static_literal_bitsBody : Cmd :=
  IF (BV.ule 32 (V "symbol") 143) (
    RETURN 8) (
    IF (BV.ule 32 (V "symbol") 255) (
      RETURN 9) (
      IF (BV.ule 32 (V "symbol") 279) (RETURN 7) (RETURN 8)))

def static_literal_bits : Proc :=
  proc ["symbol"] [] static_literal_bitsBody

def static_literal_codeBody : Cmd :=
  IF (BV.ule 32 (V "symbol") 143) (
    "canonical" ::= BV.add 32 48 (V "symbol") ;;
    "bits" ::= 8) (
    IF (BV.ule 32 (V "symbol") 255) (
      "canonical" ::= BV.add 32 400 (BV.sub 32 (V "symbol") 144) ;;
      "bits" ::= 9) (
      IF (BV.ule 32 (V "symbol") 279) (
        "canonical" ::= BV.sub 32 (V "symbol") 256 ;;
        "bits" ::= 7) (
        "canonical" ::= BV.add 32 192 (BV.sub 32 (V "symbol") 280) ;;
        "bits" ::= 8))) ;;
  "result" ::= CALL "bi_reverse" [V "canonical", V "bits"] ;;
  RETURN (V "result")

def static_literal_code : Proc :=
  proc ["symbol"] ["canonical", "bits", "result"] static_literal_codeBody

def length_extraBody : Cmd :=
  IF (BV.ult 32 (V "code") 8) (
    RETURN 0) (
    IF (BV.ult 32 (V "code") 28) (RETURN (BV.sub 32 (BV.udiv 32 (V "code") 4) 1)) (RETURN 0))

def length_extra : Proc :=
  proc ["code"] [] length_extraBody

def distance_extraBody : Cmd :=
  IF (BV.ult 32 (V "code") 4) (RETURN 0) (RETURN (BV.sub 32 (BV.udiv 32 (V "code") 2) 1))

def distance_extra : Proc :=
  proc ["code"] [] distance_extraBody

def length_baseBody : Cmd :=
  WHEN (BV.eq 32 (V "wanted") 28) (RETURN 0) ;;
  "code" ::= BV.lit 32 0 ;;
  "base" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "code") (V "wanted")) (
    "extra" ::= CALL "length_extra" [V "code"] ;;
    "base" ::= BV.add 32 (V "base") (BV.shl 32 1 (V "extra")) ;;
    "code" ::= BV.add 32 (V "code") 1) ;;
  RETURN (V "base")

def length_base : Proc :=
  proc ["wanted"] ["code", "base", "extra"] length_baseBody

def distance_baseBody : Cmd :=
  "code" ::= BV.lit 32 0 ;;
  "base" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "code") (V "wanted")) (
    "extra" ::= CALL "distance_extra" [V "code"] ;;
    "base" ::= BV.add 32 (V "base") (BV.shl 32 1 (V "extra")) ;;
    "code" ::= BV.add 32 (V "code") 1) ;;
  RETURN (V "base")

def distance_base : Proc :=
  proc ["wanted"] ["code", "base", "extra"] distance_baseBody

def compress_fixed_blockBody : Cmd :=
  "symbol_index" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "symbol_index") (A "mem" (V "state_ptr" + 2558))) (
    "distance" ::= BV.add 32 (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 2556) + V "symbol_index"))) (BV.shl 32 (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 2556) + V "symbol_index" + 1))) 8) ;;
    "literal" ::= BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 2556) + V "symbol_index" + 2)) ;;
    "symbol_index" ::= BV.add 32 (V "symbol_index") 3 ;;
    IF (BV.eq 32 (V "distance") 0) (
      "static_bits" ::= CALL "static_literal_bits" [V "literal"] ;;
      "static_code" ::= CALL "static_literal_code" [V "literal"] ;;
      CALL "send_bits" [V "state_ptr", V "static_code", V "static_bits"]) (
      ("length_code" ::= CALL "length_code" [V "literal"] ;;
       ("static_bits" ::= CALL "static_literal_bits" [BV.add 32 (V "length_code") 257] ;;
        "static_code" ::= CALL "static_literal_code" [BV.add 32 (V "length_code") 257] ;;
        CALL "send_bits" [V "state_ptr", V "static_code", V "static_bits"]) ;;
       "extra" ::= CALL "length_extra" [V "length_code"] ;;
       WHEN (!? (BV.eq 32 (V "extra") 0)) (
         "base" ::= CALL "length_base" [V "length_code"] ;;
         CALL "send_bits" [V "state_ptr", BV.sub 32 (V "literal") (V "base"), V "extra"])) ;;
      "distance" ::= BV.sub 32 (V "distance") 1 ;;
      "distance_code" ::= CALL "distance_code" [V "distance"] ;;
      "static_code" ::= CALL "bi_reverse" [V "distance_code", 5] ;;
      CALL "send_bits" [V "state_ptr", V "static_code", 5] ;;
      "extra" ::= CALL "distance_extra" [V "distance_code"] ;;
      WHEN (!? (BV.eq 32 (V "extra") 0)) (
        "base" ::= CALL "distance_base" [V "distance_code"] ;;
        CALL "send_bits" [V "state_ptr", BV.sub 32 (V "distance") (V "base"), V "extra"]))) ;;
  "static_bits" ::= CALL "static_literal_bits" [256] ;;
  "static_code" ::= CALL "static_literal_code" [256] ;;
  CALL "send_bits" [V "state_ptr", V "static_code", V "static_bits"]

def compress_fixed_block : Proc :=
  proc ["state_ptr"] ["symbol_index", "distance", "literal", "static_bits", "static_code", "length_code", "distance_code", "extra", "base"] compress_fixed_blockBody

def tr_flush_fixed_blockBody : Cmd :=
  CALL "send_bits" [V "state_ptr", BV.add 32 2 (V "last"), 3] ;;
  CALL "compress_fixed_block" [V "state_ptr"] ;;
  CALL "init_block" [V "state_ptr"] ;;
  WHEN (V "last" !=? 0) (CALL "bi_windup" [V "state_ptr"])

def tr_flush_fixed_block : Proc :=
  proc ["state_ptr", "last"] [] tr_flush_fixed_blockBody

def length_codeBody : Cmd :=
  WHEN (BV.eq 32 (V "length_minus_three") 255) (RETURN 28) ;;
  ("code" ::= BV.lit 32 0 ;;
   "base" ::= BV.lit 32 0) ;;
  WHILE (BV.ult 32 (V "code") 28) (
    IF (BV.ult 32 (V "code") 8) (
      "extra" ::= 0) (
      "extra" ::= BV.sub 32 (BV.udiv 32 (V "code") 4) 1) ;;
    "span" ::= BV.shl 32 1 (V "extra") ;;
    WHEN (BV.ult 32 (V "length_minus_three") (BV.add 32 (V "base") (V "span"))) (
      RETURN (V "code")) ;;
    "base" ::= BV.add 32 (V "base") (V "span") ;;
    "code" ::= BV.add 32 (V "code") 1) ;;
  RETURN 28

def length_code : Proc :=
  proc ["length_minus_three"] ["code", "base", "extra", "span"] length_codeBody

def distance_codeBody : Cmd :=
  IF (BV.ult 32 (V "distance_minus_one") 256) (
    "code" ::= BV.lit 32 0 ;;
    "base" ::= BV.lit 32 0 ;;
    "target" ::= V "distance_minus_one") (
    "code" ::= BV.lit 32 16 ;;
    "base" ::= BV.lit 32 2 ;;
    "target" ::= BV.lshr 32 (V "distance_minus_one") 7) ;;
  WHILE (BV.ult 32 (V "code") 30) (
    IF (BV.ult 32 (V "code") 4) (
      "extra" ::= 0) (
      "extra" ::= BV.sub 32 (BV.udiv 32 (V "code") 2) 1) ;;
    IF (BV.ult 32 (V "code") 16) (
      "span" ::= BV.shl 32 1 (V "extra")) (
      "span" ::= BV.shl 32 1 (BV.sub 32 (V "extra") 7)) ;;
    WHEN (BV.ult 32 (V "target") (BV.add 32 (V "base") (V "span"))) (RETURN (V "code")) ;;
    "base" ::= BV.add 32 (V "base") (V "span") ;;
    "code" ::= BV.add 32 (V "code") 1) ;;
  RETURN 29

def distance_code : Proc :=
  proc ["distance_minus_one"] ["code", "base", "extra", "span", "target"] distance_codeBody

def tr_tallyBody : Cmd :=
  "mem"⟦A "mem" (V "state_ptr" + 2556) + A "mem" (V "state_ptr" + 2558)⟧ ::= BV.cast 8 (V "dist_arg") ;;
  "mem"⟦A "mem" (V "state_ptr" + 2556) + A "mem" (V "state_ptr" + 2558) + 1⟧ ::= BV.cast 8 (BV.lshr 32 (V "dist_arg") 8) ;;
  "mem"⟦A "mem" (V "state_ptr" + 2556) + A "mem" (V "state_ptr" + 2558) + 2⟧ ::= BV.cast 8 (V "lc") ;;
  "mem"⟦V "state_ptr" + 2558⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 2558)) 3 ;;
  IF (BV.eq 32 (V "dist_arg") 0) (
    "frequency_addr" ::= V "state_ptr" + 37 + V "lc" * 2 ;;
    "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) 1) (
    "mem"⟦V "state_ptr" + 2562⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 2562)) 1 ;;
    "dist" ::= BV.sub 32 (V "dist_arg") 1 ;;
    "length_code" ::= CALL "length_code" [V "lc"] ;;
    "distance_code" ::= CALL "distance_code" [V "dist"] ;;
    ("frequency_addr" ::= V "state_ptr" + 37 + BV.add 32 (V "length_code") 257 * 2 ;;
     "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) 1) ;;
    "frequency_addr" ::= V "state_ptr" + 1183 + V "distance_code" * 2 ;;
    "mem"⟦V "frequency_addr"⟧ ::= BV.add 16 (A "mem" (V "frequency_addr")) 1) ;;
  IF (BV.eq 32 (A "mem" (V "state_ptr" + 2558)) (A "mem" (V "state_ptr" + 2559))) (
    RETURN 1) (
    RETURN 0)

def tr_tally : Proc :=
  proc ["state_ptr", "dist_arg", "lc"] ["dist", "length_code", "distance_code", "frequency_addr"] tr_tallyBody

def deflate_slowBody : Cmd :=
  ("strm" ::= A "mem" (V "state_ptr" + 0) ;;
   "running" ::= 1) ;;
  WHILE (V "running" ==? 1) (
    WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 29)) 262) (
      CALL "fill_window" [V "state_ptr"] ;;
      WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 29)) 262 &&? V "flush" ==? 0) (RETURN 0) ;;
      WHEN (A "mem" (V "state_ptr" + 29) ==? 0) ("running" ::= 0)) ;;
    WHEN (V "running" ==? 1) (
      ("hash_head" ::= 0 ;;
       WHEN (BV.ule 32 3 (A "mem" (V "state_ptr" + 29))) (
         "hash_head" ::= CALL "insert_string" [V "state_ptr", A "mem" (V "state_ptr" + 27)]) ;;
       "mem"⟦V "state_ptr" + 30⟧ ::= A "mem" (V "state_ptr" + 24) ;;
       "mem"⟦V "state_ptr" + 25⟧ ::= A "mem" (V "state_ptr" + 28) ;;
       "mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 2 ;;
       WHEN (V "hash_head" !=? 0 &&? BV.ult 32 (A "mem" (V "state_ptr" + 30)) (A "mem" (V "state_ptr" + 32)) &&? BV.ule 32 (BV.sub 32 (A "mem" (V "state_ptr" + 27)) (V "hash_head")) (BV.sub 32 (A "mem" (V "state_ptr" + 11)) 262)) (
         "match_len" ::= CALL "longest_match" [V "state_ptr", V "hash_head"] ;;
         "mem"⟦V "state_ptr" + 24⟧ ::= V "match_len" ;;
         WHEN (BV.ule 32 (A "mem" (V "state_ptr" + 24)) 5 &&? (A "mem" (V "state_ptr" + 34) ==? 1 ||? BV.eq 32 (A "mem" (V "state_ptr" + 24)) 3 &&? BV.ult 32 4096 (BV.sub 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 28))))) (
           "mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 2))) ;;
      IF (BV.ule 32 3 (A "mem" (V "state_ptr" + 30)) &&? BV.ule 32 (A "mem" (V "state_ptr" + 24)) (A "mem" (V "state_ptr" + 30))) (
        "block_full" ::= CALL "tr_tally" [V "state_ptr", BV.sub 32 (BV.sub 32 (A "mem" (V "state_ptr" + 27)) 1) (A "mem" (V "state_ptr" + 25)), BV.sub 32 (A "mem" (V "state_ptr" + 30)) 3] ;;
        ("max_insert" ::= BV.sub 32 (BV.add 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 29))) 3 ;;
         "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) (BV.sub 32 (A "mem" (V "state_ptr" + 30)) 1) ;;
         "mem"⟦V "state_ptr" + 30⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 30)) 2 ;;
         "inserting" ::= 1 ;;
         WHILE (V "inserting" ==? 1) (
           "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1 ;;
           WHEN (BV.ule 32 (A "mem" (V "state_ptr" + 27)) (V "max_insert")) (
             "hash_head" ::= CALL "insert_string" [V "state_ptr", A "mem" (V "state_ptr" + 27)]) ;;
           "mem"⟦V "state_ptr" + 30⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 30)) 1 ;;
           WHEN (A "mem" (V "state_ptr" + 30) ==? 0) ("inserting" ::= 0)) ;;
         "mem"⟦V "state_ptr" + 26⟧ ::= 0 ;;
         "mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 2 ;;
         "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1) ;;
        WHEN (V "block_full" !=? 0) (
          ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
              "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
              "block_buf" ::= 0) ;;
            "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
           CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
           "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
           CALL "flush_pending" [V "strm"]) ;;
          WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0))) (
        IF (A "mem" (V "state_ptr" + 26) !=? 0) (
          "block_full" ::= CALL "tr_tally" [V "state_ptr", 0, A "mem" (A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27) - 1)] ;;
          WHEN (V "block_full" !=? 0) (
            (IF (A "mem" (V "state_ptr" + 23) >=? 0) (
               "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
               "block_buf" ::= 0) ;;
             "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
            CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
            "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
            CALL "flush_pending" [V "strm"]) ;;
          "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1 ;;
          "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) 1 ;;
          WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)) (
          "mem"⟦V "state_ptr" + 26⟧ ::= 1 ;;
          "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1 ;;
          "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) 1)))) ;;
  WHEN (A "mem" (V "state_ptr" + 26) !=? 0) (
    "block_full" ::= CALL "tr_tally" [V "state_ptr", 0, A "mem" (A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27) - 1)] ;;
    "mem"⟦V "state_ptr" + 26⟧ ::= 0) ;;
  IF (A "mem" (V "state_ptr" + 27) <? 2) (
    "mem"⟦V "state_ptr" + 2563⟧ ::= A "mem" (V "state_ptr" + 27)) (
    "mem"⟦V "state_ptr" + 2563⟧ ::= BV.lit 32 2) ;;
  IF (V "flush" ==? 4) (
    ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
        "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
        "block_buf" ::= 0) ;;
      "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
     CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 1] ;;
     "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
     CALL "flush_pending" [V "strm"]) ;;
    IF (A "mem" (V "strm" + 4) ==? 0) (RETURN 2) (RETURN 3)) (
    WHEN (A "mem" (V "state_ptr" + 2558) !=? 0) (
      ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
          "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
          "block_buf" ::= 0) ;;
        "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
       CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
       "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
       CALL "flush_pending" [V "strm"]) ;;
      WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)) ;;
    RETURN 1)

def deflate_slow : Proc :=
  proc ["state_ptr", "flush"] ["strm", "running", "hash_head", "match_len", "block_full", "max_insert", "inserting", "block_buf", "stored_len"] deflate_slowBody

def insert_stringBody : Cmd :=
  "mem"⟦V "state_ptr" + 18⟧ ::= BV.band 32 (BV.xor 32 (BV.shl 32 (A "mem" (V "state_ptr" + 18)) (A "mem" (V "state_ptr" + 22))) (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 14) + V "string_index" + 2)))) (A "mem" (V "state_ptr" + 21)) ;;
  "hash_head" ::= BV.cast 16 (A "mem" (A "mem" (V "state_ptr" + 17) + A "mem" (V "state_ptr" + 18))) ;;
  "mem"⟦A "mem" (V "state_ptr" + 16) + BV.band 32 (V "string_index") (A "mem" (V "state_ptr" + 13))⟧ ::= BV.cast 16 (V "hash_head") ;;
  "mem"⟦A "mem" (V "state_ptr" + 17) + A "mem" (V "state_ptr" + 18)⟧ ::= BV.cast 16 (V "string_index") ;;
  RETURN (V "hash_head")

def insert_string : Proc :=
  proc ["state_ptr", "string_index"] ["hash_head"] insert_stringBody

def deflate_fastBody : Cmd :=
  "strm" ::= A "mem" (V "state_ptr" + 0) ;;
  "running" ::= 1 ;;
  WHILE (V "running" ==? 1) (
    WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 29)) 262) (
      CALL "fill_window" [V "state_ptr"] ;;
      WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 29)) 262 &&? V "flush" ==? 0) (RETURN 0) ;;
      WHEN (A "mem" (V "state_ptr" + 29) ==? 0) ("running" ::= 0)) ;;
    WHEN (V "running" ==? 1) (
      ("hash_head" ::= 0 ;;
       WHEN (BV.ule 32 3 (A "mem" (V "state_ptr" + 29))) (
         "hash_head" ::= CALL "insert_string" [V "state_ptr", A "mem" (V "state_ptr" + 27)])) ;;
      WHEN (V "hash_head" !=? 0 &&? BV.ule 32 (BV.sub 32 (A "mem" (V "state_ptr" + 27)) (V "hash_head")) (BV.sub 32 (A "mem" (V "state_ptr" + 11)) 262)) (
        "match_len" ::= CALL "longest_match" [V "state_ptr", V "hash_head"] ;;
        "mem"⟦V "state_ptr" + 24⟧ ::= V "match_len") ;;
      IF (BV.ule 32 3 (A "mem" (V "state_ptr" + 24))) (
        "block_full" ::= CALL "tr_tally" [V "state_ptr", BV.sub 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 28)), BV.sub 32 (A "mem" (V "state_ptr" + 24)) 3] ;;
        "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) (A "mem" (V "state_ptr" + 24)) ;;
        IF (BV.ule 32 (A "mem" (V "state_ptr" + 24)) (A "mem" (V "state_ptr" + 32)) &&? BV.ule 32 3 (A "mem" (V "state_ptr" + 29))) (
          "mem"⟦V "state_ptr" + 24⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 24)) 1 ;;
          "inserting" ::= 1 ;;
          WHILE (V "inserting" ==? 1) (
            "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1 ;;
            "hash_head" ::= CALL "insert_string" [V "state_ptr", A "mem" (V "state_ptr" + 27)] ;;
            "mem"⟦V "state_ptr" + 24⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 24)) 1 ;;
            WHEN (A "mem" (V "state_ptr" + 24) ==? 0) ("inserting" ::= 0)) ;;
          "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1) (
          "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 24)) ;;
          "mem"⟦V "state_ptr" + 24⟧ ::= BV.lit 32 0 ;;
          "mem"⟦V "state_ptr" + 18⟧ ::= BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27))) ;;
          "mem"⟦V "state_ptr" + 18⟧ ::= BV.band 32 (BV.xor 32 (BV.shl 32 (A "mem" (V "state_ptr" + 18)) (A "mem" (V "state_ptr" + 22))) (BV.cast 8 (A "mem" (A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27) + 1)))) (A "mem" (V "state_ptr" + 21)))) (
        "block_full" ::= CALL "tr_tally" [V "state_ptr", 0, A "mem" (A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27))] ;;
        "mem"⟦V "state_ptr" + 29⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 29)) 1 ;;
        "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1) ;;
      WHEN (V "block_full" !=? 0) (
        ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
            "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
            "block_buf" ::= 0) ;;
          "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
         CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
         "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
         CALL "flush_pending" [V "strm"]) ;;
        WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)))) ;;
  IF (A "mem" (V "state_ptr" + 27) <? 2) (
    "mem"⟦V "state_ptr" + 2563⟧ ::= A "mem" (V "state_ptr" + 27)) (
    "mem"⟦V "state_ptr" + 2563⟧ ::= BV.lit 32 2) ;;
  IF (V "flush" ==? 4) (
    ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
        "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
        "block_buf" ::= 0) ;;
      "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
     CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 1] ;;
     "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
     CALL "flush_pending" [V "strm"]) ;;
    IF (A "mem" (V "strm" + 4) ==? 0) (RETURN 2) (RETURN 3)) (
    WHEN (A "mem" (V "state_ptr" + 2558) !=? 0) (
      ((IF (A "mem" (V "state_ptr" + 23) >=? 0) (
          "block_buf" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 23)) (
          "block_buf" ::= 0) ;;
        "stored_len" ::= A "mem" (V "state_ptr" + 27) - A "mem" (V "state_ptr" + 23)) ;;
       CALL "tr_flush_block" [V "state_ptr", V "block_buf", V "stored_len", 0] ;;
       "mem"⟦V "state_ptr" + 23⟧ ::= A "mem" (V "state_ptr" + 27) ;;
       CALL "flush_pending" [V "strm"]) ;;
      WHEN (A "mem" (V "strm" + 4) ==? 0) (RETURN 0)) ;;
    RETURN 1)

def deflate_fast : Proc :=
  proc ["state_ptr", "flush"] ["strm", "running", "hash_head", "match_len", "block_full", "inserting", "block_buf", "stored_len"] deflate_fastBody

def longest_matchBody : Cmd :=
  ("cur_match" ::= BV.cast 32 (V "cur_match_arg") ;;
   "chain_length" ::= BV.cast 32 (A "mem" (V "state_ptr" + 31)) ;;
   "best_len" ::= BV.cast 32 (A "mem" (V "state_ptr" + 30)) ;;
   "nice_match" ::= A "mem" (V "state_ptr" + 36) ;;
   IF (BV.ult 32 (BV.sub 32 (A "mem" (V "state_ptr" + 11)) 262) (A "mem" (V "state_ptr" + 27))) (
     "limit" ::= BV.sub 32 (A "mem" (V "state_ptr" + 27)) (BV.sub 32 (A "mem" (V "state_ptr" + 11)) 262)) (
     "limit" ::= 0) ;;
   "wmask" ::= A "mem" (V "state_ptr" + 13) ;;
   WHEN (BV.ule 32 (A "mem" (V "state_ptr" + 35)) (A "mem" (V "state_ptr" + 30))) (
     "chain_length" ::= BV.lshr 32 (V "chain_length") 2) ;;
   WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 29)) (V "nice_match")) (
     "nice_match" ::= A "mem" (V "state_ptr" + 29)) ;;
   "searching" ::= 1) ;;
  WHILE (V "searching" ==? 1 &&? V "limit" <? V "cur_match" &&? V "chain_length" !=? 0) (
    ("scan" ::= A "mem" (V "state_ptr" + 14) + A "mem" (V "state_ptr" + 27) ;;
     "match" ::= A "mem" (V "state_ptr" + 14) + V "cur_match" ;;
     "len" ::= 0 ;;
     "comparing" ::= 1 ;;
     WHILE (V "comparing" ==? 1 &&? V "len" <? 258) (
       IF (BV.eq 8 (A "mem" (V "scan" + V "len")) (A "mem" (V "match" + V "len"))) (
         "len" ::= V "len" + 1) (
         "comparing" ::= 0)) ;;
     WHEN (V "best_len" <? V "len") (
       "mem"⟦V "state_ptr" + 28⟧ ::= V "cur_match" ;;
       "best_len" ::= V "len" ;;
       WHEN (V "nice_match" <=? V "len") ("searching" ::= 0))) ;;
    WHEN (V "searching" ==? 1) (
      "cur_match" ::= BV.cast 16 (A "mem" (A "mem" (V "state_ptr" + 16) + BV.band 32 (V "cur_match") (V "wmask"))) ;;
      "chain_length" ::= BV.sub 32 (V "chain_length") 1)) ;;
  IF (BV.ule 32 (V "best_len") (A "mem" (V "state_ptr" + 29))) (
    RETURN (V "best_len")) (
    RETURN (A "mem" (V "state_ptr" + 29)))

def longest_match : Proc :=
  proc ["state_ptr", "cur_match_arg"] ["cur_match", "chain_length", "scan", "match", "len", "best_len", "nice_match", "limit", "wmask", "searching", "comparing"] longest_matchBody

def uncompress2Body : Cmd :=
  ("stream_ptr" ::= CALL "arena_alloc" [14] ;;
   "buf" ::= CALL "arena_alloc" [1] ;;
   WHEN (V "stream_ptr" <? 0 ||? V "buf" <? 0) (RETURN (Expr.lit (-4))) ;;
   "len" ::= BV.cast 64 (A "mem" (V "sourceLen")) ;;
   IF (!? (BV.eq 64 (A "mem" (V "destLen")) 0)) (
     "left" ::= BV.cast 64 (A "mem" (V "destLen")) ;;
     "mem"⟦V "destLen"⟧ ::= BV.lit 64 0) (
     "left" ::= BV.lit 64 1 ;;
     "dest" ::= V "buf") ;;
   "mem"⟦V "stream_ptr" + 0⟧ ::= V "source" ;;
   "mem"⟦V "stream_ptr" + 1⟧ ::= BV.lit 32 0 ;;
   "mem"⟦V "stream_ptr" + 8⟧ ::= 0 ;;
   "mem"⟦V "stream_ptr" + 9⟧ ::= 0 ;;
   "mem"⟦V "stream_ptr" + 10⟧ ::= 0 ;;
   "err" ::= CALL "inflateInit" [V "stream_ptr", 186, 14] ;;
   WHEN (V "err" !=? 0) (RETURN (V "err")) ;;
   "mem"⟦V "stream_ptr" + 3⟧ ::= V "dest" ;;
   "mem"⟦V "stream_ptr" + 4⟧ ::= BV.lit 32 0) ;;
  ("err" ::= 0 ;;
   WHILE (V "err" ==? 0) (
     (WHEN (BV.eq 32 (A "mem" (V "stream_ptr" + 4)) 0) (
        IF (BV.ult 64 (BV.lit 64 4294967295) (V "left")) (
          "mem"⟦V "stream_ptr" + 4⟧ ::= BV.lit 32 4294967295) (
          "mem"⟦V "stream_ptr" + 4⟧ ::= BV.cast 32 (V "left")) ;;
        "left" ::= BV.sub 64 (V "left") (A "mem" (V "stream_ptr" + 4))) ;;
      WHEN (BV.eq 32 (A "mem" (V "stream_ptr" + 1)) 0) (
        IF (BV.ult 64 (BV.lit 64 4294967295) (V "len")) (
          "mem"⟦V "stream_ptr" + 1⟧ ::= BV.lit 32 4294967295) (
          "mem"⟦V "stream_ptr" + 1⟧ ::= BV.cast 32 (V "len")) ;;
        "len" ::= BV.sub 64 (V "len") (A "mem" (V "stream_ptr" + 1)))) ;;
     "err" ::= CALL "inflate" [V "stream_ptr", 0])) ;;
  "mem"⟦V "sourceLen"⟧ ::= BV.sub 64 (A "mem" (V "sourceLen")) (BV.add 64 (V "len") (A "mem" (V "stream_ptr" + 1))) ;;
  IF (V "dest" !=? V "buf") (
    "mem"⟦V "destLen"⟧ ::= A "mem" (V "stream_ptr" + 5)) (
    WHEN (!? (BV.eq 64 (A "mem" (V "stream_ptr" + 5)) 0) &&? V "err" ==? (Expr.lit (-5))) (
      "left" ::= BV.lit 64 1)) ;;
  CALL "inflateEnd" [V "stream_ptr"] ;;
  IF (V "err" ==? 1) (
    RETURN 0) (
    IF (V "err" ==? 2) (
      RETURN (Expr.lit (-3))) (
      IF (V "err" ==? (Expr.lit (-5)) &&? !? (BV.eq 64 (BV.add 64 (V "left") (A "mem" (V "stream_ptr" + 4))) 0)) (
        RETURN (Expr.lit (-3))) (
        RETURN (V "err"))))

def uncompress2 : Proc :=
  proc ["dest", "destLen", "source", "sourceLen"] ["stream_ptr", "err", "len", "left", "buf"] uncompress2Body

def uncompressBody : Cmd :=
  "source_len_ptr" ::= CALL "arena_alloc" [1] ;;
  WHEN (V "source_len_ptr" <? 0) (RETURN (Expr.lit (-4))) ;;
  "mem"⟦V "source_len_ptr"⟧ ::= BV.cast 64 (V "sourceLenValue") ;;
  "result" ::= CALL "uncompress2" [V "dest", V "destLen", V "source", V "source_len_ptr"] ;;
  RETURN (V "result")

def uncompress : Proc :=
  proc ["dest", "destLen", "source", "sourceLenValue"] ["source_len_ptr", "result"] uncompressBody

def inflateBody : Cmd :=
  ("checked" ::= CALL "inflateStateCheck" [V "strm"] ;;
   WHEN (V "checked" !=? 0 ||? A "mem" (V "strm" + 3) ==? 0 ||? A "mem" (V "strm" + 0) ==? 0 &&? A "mem" (V "strm" + 1) !=? 0) (
     RETURN (Expr.lit (-2))) ;;
   "state_ptr" ::= A "mem" (V "strm" + 7) ;;
   WHEN (A "mem" (V "state_ptr" + 1) ==? 16191) ("mem"⟦V "state_ptr" + 1⟧ ::= 16192) ;;
   ("put" ::= A "mem" (V "strm" + 3) ;;
    "left_reg" ::= BV.cast 32 (A "mem" (V "strm" + 4)) ;;
    "next_reg" ::= A "mem" (V "strm" + 0) ;;
    "have_reg" ::= BV.cast 32 (A "mem" (V "strm" + 1)) ;;
    "hold_reg" ::= BV.cast 64 (A "mem" (V "state_ptr" + 15)) ;;
    "bits_reg" ::= BV.cast 32 (A "mem" (V "state_ptr" + 16))) ;;
   "in_start" ::= V "have_reg" ;;
   "out_start" ::= V "left_reg" ;;
   "ret" ::= 0 ;;
   "leaving" ::= 0) ;;
  WHILE (V "leaving" ==? 0) (
    WHEN (A "mem" (V "state_ptr" + 1) ==? 16180) (
      IF (A "mem" (V "state_ptr" + 3) ==? 0) (
        "mem"⟦V "state_ptr" + 1⟧ ::= 16192) (
        (WHILE (BV.ult 32 (V "bits_reg") 16 &&? !? (BV.eq 32 (V "have_reg") 0)) (
           "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
           "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
           "next_reg" ::= V "next_reg" + 1 ;;
           "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
         WHEN (BV.ult 32 (V "bits_reg") 16) ("leaving" ::= 1)) ;;
        WHEN (V "leaving" ==? 0) (
          IF (!? (BV.eq 32 (BV.urem 32 (BV.add 32 (BV.shl 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 8) 1)) 8) (BV.lshr 32 (V "hold_reg") 8)) 31) 0)) (
            "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
            IF (!? (BV.eq 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 4) 1)) 8)) (
              "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
              ("hold_reg" ::= BV.lshr 64 (V "hold_reg") 4 ;;
               "bits_reg" ::= BV.sub 32 (V "bits_reg") 4) ;;
              "len" ::= BV.add 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 4) 1)) 8 ;;
              WHEN (BV.eq 32 (A "mem" (V "state_ptr" + 10)) 0) (
                "mem"⟦V "state_ptr" + 10⟧ ::= V "len") ;;
              IF (BV.ult 32 15 (V "len") ||? BV.ult 32 (A "mem" (V "state_ptr" + 10)) (V "len")) (
                "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
                "mem"⟦V "state_ptr" + 6⟧ ::= BV.shl 32 1 (V "len") ;;
                "mem"⟦V "state_ptr" + 5⟧ ::= 0 ;;
                "checksum" ::= CALL "adler32" [0, 0, 0] ;;
                "mem"⟦V "strm" + 12⟧ ::= V "checksum" ;;
                "mem"⟦V "state_ptr" + 7⟧ ::= V "checksum" ;;
                IF (!? (BV.eq 32 (BV.band 32 (V "hold_reg") 512) 0)) (
                  "mem"⟦V "state_ptr" + 1⟧ ::= 16189) (
                  "mem"⟦V "state_ptr" + 1⟧ ::= 16191) ;;
                "hold_reg" ::= BV.lit 64 0 ;;
                "bits_reg" ::= BV.lit 32 0)))))) ;;
    (WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16189) (
       (WHILE (BV.ult 32 (V "bits_reg") 32 &&? !? (BV.eq 32 (V "have_reg") 0)) (
          "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
          "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
          "next_reg" ::= V "next_reg" + 1 ;;
          "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
        WHEN (BV.ult 32 (V "bits_reg") 32) ("leaving" ::= 1)) ;;
       WHEN (V "leaving" ==? 0) (
         "checksum" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "hold_reg") 255) 24) (BV.shl 32 (BV.band 32 (V "hold_reg") 65280) 8)) (BV.bor 32 (BV.band 32 (BV.lshr 32 (V "hold_reg") 8) 65280) (BV.band 32 (BV.lshr 32 (V "hold_reg") 24) 255)) ;;
         "mem"⟦V "strm" + 12⟧ ::= V "checksum" ;;
         "mem"⟦V "state_ptr" + 7⟧ ::= V "checksum" ;;
         ("hold_reg" ::= BV.lit 64 0 ;;
          "bits_reg" ::= BV.lit 32 0) ;;
         "mem"⟦V "state_ptr" + 1⟧ ::= 16190)) ;;
     WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16190) (
       IF (A "mem" (V "state_ptr" + 4) ==? 0) (
         "ret" ::= 2 ;;
         "leaving" ::= 1) (
         "checksum" ::= CALL "adler32" [0, 0, 0] ;;
         "mem"⟦V "strm" + 12⟧ ::= V "checksum" ;;
         "mem"⟦V "state_ptr" + 7⟧ ::= V "checksum" ;;
         "mem"⟦V "state_ptr" + 1⟧ ::= 16191))) ;;
    (WHEN (A "mem" (V "state_ptr" + 1) ==? 16191 &&? (V "flush" ==? 5 ||? V "flush" ==? 6)) (
       "leaving" ::= 1) ;;
     WHEN (V "leaving" ==? 0 &&? (A "mem" (V "state_ptr" + 1) ==? 16191 ||? A "mem" (V "state_ptr" + 1) ==? 16192)) (
       IF (A "mem" (V "state_ptr" + 2) !=? 0) (
         ("drop_count" ::= BV.band 32 (V "bits_reg") 7 ;;
          "hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "drop_count") ;;
          "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "drop_count")) ;;
         "mem"⟦V "state_ptr" + 1⟧ ::= 16206) (
         (WHILE (BV.ult 32 (V "bits_reg") 3 &&? !? (BV.eq 32 (V "have_reg") 0)) (
            "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
            "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
            "next_reg" ::= V "next_reg" + 1 ;;
            "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
          WHEN (BV.ult 32 (V "bits_reg") 3) ("leaving" ::= 1)) ;;
         WHEN (V "leaving" ==? 0) (
           "mem"⟦V "state_ptr" + 2⟧ ::= BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 1) 1) ;;
           ("hold_reg" ::= BV.lshr 64 (V "hold_reg") 1 ;;
            "bits_reg" ::= BV.sub 32 (V "bits_reg") 1) ;;
           "block_type" ::= BV.cast 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 2) 1)) ;;
           IF (BV.eq 32 (V "block_type") 0) (
             "mem"⟦V "state_ptr" + 1⟧ ::= 16193) (
             IF (BV.eq 32 (V "block_type") 1) (
               CALL "fixedtables" [V "state_ptr"] ;;
               "mem"⟦V "state_ptr" + 1⟧ ::= 16199) (
               IF (BV.eq 32 (V "block_type") 2) (
                 "mem"⟦V "state_ptr" + 1⟧ ::= 16196) (
                 "mem"⟦V "state_ptr" + 1⟧ ::= 16209))) ;;
           "hold_reg" ::= BV.lshr 64 (V "hold_reg") 2 ;;
           "bits_reg" ::= BV.sub 32 (V "bits_reg") 2)))) ;;
    (WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16193) (
       ("drop_count" ::= BV.band 32 (V "bits_reg") 7 ;;
        "hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "drop_count") ;;
        "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "drop_count")) ;;
       (WHILE (BV.ult 32 (V "bits_reg") 32 &&? !? (BV.eq 32 (V "have_reg") 0)) (
          "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
          "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
          "next_reg" ::= V "next_reg" + 1 ;;
          "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
        WHEN (BV.ult 32 (V "bits_reg") 32) ("leaving" ::= 1)) ;;
       WHEN (V "leaving" ==? 0) (
         IF (!? (BV.eq 16 (BV.band 32 (V "hold_reg") 65535) (BV.xor 16 (BV.lshr 32 (V "hold_reg") 16) 65535))) (
           "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
           "mem"⟦V "state_ptr" + 17⟧ ::= BV.band 32 (V "hold_reg") 65535 ;;
           ("hold_reg" ::= BV.lit 64 0 ;;
            "bits_reg" ::= BV.lit 32 0) ;;
           "mem"⟦V "state_ptr" + 1⟧ ::= 16194))) ;;
     WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16194) (
       "mem"⟦V "state_ptr" + 1⟧ ::= 16195)) ;;
    WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16195) (
      "copy" ::= BV.cast 32 (A "mem" (V "state_ptr" + 17)) ;;
      IF (!? (BV.eq 32 (V "copy") 0)) (
        WHEN (BV.ult 32 (V "have_reg") (V "copy")) ("copy" ::= V "have_reg") ;;
        WHEN (BV.ult 32 (V "left_reg") (V "copy")) ("copy" ::= V "left_reg") ;;
        IF (BV.eq 32 (V "copy") 0) (
          "leaving" ::= 1) (
          CALL "zmemcpy" [V "put", V "next_reg", V "copy"] ;;
          "have_reg" ::= BV.sub 32 (V "have_reg") (V "copy") ;;
          "next_reg" ::= V "next_reg" + V "copy" ;;
          "left_reg" ::= BV.sub 32 (V "left_reg") (V "copy") ;;
          "put" ::= V "put" + V "copy" ;;
          "mem"⟦V "state_ptr" + 17⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 17)) (V "copy"))) (
        "mem"⟦V "state_ptr" + 1⟧ ::= 16191)) ;;
    (WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16196) (
       (WHILE (BV.ult 32 (V "bits_reg") 14 &&? !? (BV.eq 32 (V "have_reg") 0)) (
          "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
          "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
          "next_reg" ::= V "next_reg" + 1 ;;
          "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
        WHEN (BV.ult 32 (V "bits_reg") 14) ("leaving" ::= 1)) ;;
       WHEN (V "leaving" ==? 0) (
         "mem"⟦V "state_ptr" + 25⟧ ::= BV.add 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 5) 1)) 257 ;;
         ("hold_reg" ::= BV.lshr 64 (V "hold_reg") 5 ;;
          "bits_reg" ::= BV.sub 32 (V "bits_reg") 5) ;;
         "mem"⟦V "state_ptr" + 26⟧ ::= BV.add 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 5) 1)) 1 ;;
         ("hold_reg" ::= BV.lshr 64 (V "hold_reg") 5 ;;
          "bits_reg" ::= BV.sub 32 (V "bits_reg") 5) ;;
         "mem"⟦V "state_ptr" + 24⟧ ::= BV.add 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 4) 1)) 4 ;;
         ("hold_reg" ::= BV.lshr 64 (V "hold_reg") 4 ;;
          "bits_reg" ::= BV.sub 32 (V "bits_reg") 4) ;;
         IF (BV.ult 32 286 (A "mem" (V "state_ptr" + 25)) ||? BV.ult 32 30 (A "mem" (V "state_ptr" + 26))) (
           "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
           "mem"⟦V "state_ptr" + 27⟧ ::= BV.lit 32 0 ;;
           "mem"⟦V "state_ptr" + 1⟧ ::= 16197))) ;;
     WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16197) (
       WHILE (V "leaving" ==? 0 &&? BV.ult 32 (A "mem" (V "state_ptr" + 27)) (A "mem" (V "state_ptr" + 24))) (
         (WHILE (BV.ult 32 (V "bits_reg") 3 &&? !? (BV.eq 32 (V "have_reg") 0)) (
            "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
            "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
            "next_reg" ::= V "next_reg" + 1 ;;
            "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
          WHEN (BV.ult 32 (V "bits_reg") 3) ("leaving" ::= 1)) ;;
         WHEN (V "leaving" ==? 0) (
           "lens_index" ::= A "mem" (127 + A "mem" (V "state_ptr" + 27)) ;;
           "mem"⟦V "state_ptr" + 29 + V "lens_index"⟧ ::= BV.cast 16 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 3) 1)) ;;
           "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1 ;;
           "hold_reg" ::= BV.lshr 64 (V "hold_reg") 3 ;;
           "bits_reg" ::= BV.sub 32 (V "bits_reg") 3)) ;;
       WHEN (V "leaving" ==? 0) (
         WHILE (BV.ult 32 (A "mem" (V "state_ptr" + 27)) 19) (
           "lens_index" ::= A "mem" (127 + A "mem" (V "state_ptr" + 27)) ;;
           "mem"⟦V "state_ptr" + 29 + V "lens_index"⟧ ::= BV.cast 16 0 ;;
           "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1) ;;
         "mem"⟦V "state_ptr" + 28⟧ ::= V "state_ptr" + 637 ;;
         "mem"⟦V "state_ptr" + 20⟧ ::= A "mem" (V "state_ptr" + 28) ;;
         "mem"⟦V "state_ptr" + 22⟧ ::= BV.lit 32 7 ;;
         "table_ret" ::= CALL "inflate_table" [0, V "state_ptr" + 29, 19, V "state_ptr" + 28, V "state_ptr" + 22, V "state_ptr" + 349] ;;
         IF (V "table_ret" !=? 0) (
           "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
           "mem"⟦V "state_ptr" + 27⟧ ::= BV.lit 32 0 ;;
           "mem"⟦V "state_ptr" + 1⟧ ::= 16198))) ;;
     WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16198) (
       WHILE (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16198 &&? BV.ult 32 (A "mem" (V "state_ptr" + 27)) (BV.add 32 (A "mem" (V "state_ptr" + 25)) (A "mem" (V "state_ptr" + 26)))) (
         (("here_index" ::= BV.cast 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (A "mem" (V "state_ptr" + 22))) 1)) ;;
           "here_addr" ::= A "mem" (V "state_ptr" + 20) + V "here_index" * 3 ;;
           "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
           "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
           "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
          WHILE (BV.ult 32 (V "bits_reg") (V "here_bits") &&? !? (BV.eq 32 (V "have_reg") 0)) (
            ("have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
             "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
             "next_reg" ::= V "next_reg" + 1 ;;
             "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
            "here_index" ::= BV.cast 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (A "mem" (V "state_ptr" + 22))) 1)) ;;
            "here_addr" ::= A "mem" (V "state_ptr" + 20) + V "here_index" * 3 ;;
            "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
            "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
            "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
          WHEN (BV.ult 32 (V "bits_reg") (V "here_bits")) ("leaving" ::= 1)) ;;
         WHEN (V "leaving" ==? 0) (
           IF (BV.ult 16 (V "here_val") 16) (
             ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "here_bits") ;;
              "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "here_bits")) ;;
             "mem"⟦V "state_ptr" + 29 + A "mem" (V "state_ptr" + 27)⟧ ::= BV.cast 16 (V "here_val") ;;
             "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1) (
             IF (BV.eq 16 (V "here_val") 16) (
               (WHILE (BV.ult 32 (V "bits_reg") (BV.add 32 (V "here_bits") 2) &&? !? (BV.eq 32 (V "have_reg") 0)) (
                  "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
                  "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
                  "next_reg" ::= V "next_reg" + 1 ;;
                  "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
                WHEN (BV.ult 32 (V "bits_reg") (BV.add 32 (V "here_bits") 2)) (
                  "leaving" ::= 1)) ;;
               WHEN (V "leaving" ==? 0) (
                 ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "here_bits") ;;
                  "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "here_bits")) ;;
                 IF (BV.eq 32 (A "mem" (V "state_ptr" + 27)) 0) (
                   "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
                   "repeat_len" ::= A "mem" (V "state_ptr" + 29 + BV.sub 32 (A "mem" (V "state_ptr" + 27)) 1) ;;
                   "copy" ::= BV.add 32 3 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 2) 1)) ;;
                   "hold_reg" ::= BV.lshr 64 (V "hold_reg") 2 ;;
                   "bits_reg" ::= BV.sub 32 (V "bits_reg") 2))) (
               IF (BV.eq 16 (V "here_val") 17) (
                 (WHILE (BV.ult 32 (V "bits_reg") (BV.add 32 (V "here_bits") 3) &&? !? (BV.eq 32 (V "have_reg") 0)) (
                    "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
                    "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
                    "next_reg" ::= V "next_reg" + 1 ;;
                    "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
                  WHEN (BV.ult 32 (V "bits_reg") (BV.add 32 (V "here_bits") 3)) (
                    "leaving" ::= 1)) ;;
                 WHEN (V "leaving" ==? 0) (
                   ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "here_bits") ;;
                    "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "here_bits")) ;;
                   "repeat_len" ::= BV.lit 16 0 ;;
                   "copy" ::= BV.add 32 3 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 3) 1)) ;;
                   "hold_reg" ::= BV.lshr 64 (V "hold_reg") 3 ;;
                   "bits_reg" ::= BV.sub 32 (V "bits_reg") 3)) (
                 (WHILE (BV.ult 32 (V "bits_reg") (BV.add 32 (V "here_bits") 7) &&? !? (BV.eq 32 (V "have_reg") 0)) (
                    "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
                    "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
                    "next_reg" ::= V "next_reg" + 1 ;;
                    "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
                  WHEN (BV.ult 32 (V "bits_reg") (BV.add 32 (V "here_bits") 7)) (
                    "leaving" ::= 1)) ;;
                 WHEN (V "leaving" ==? 0) (
                   ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "here_bits") ;;
                    "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "here_bits")) ;;
                   "repeat_len" ::= BV.lit 16 0 ;;
                   "copy" ::= BV.add 32 11 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 7) 1)) ;;
                   "hold_reg" ::= BV.lshr 64 (V "hold_reg") 7 ;;
                   "bits_reg" ::= BV.sub 32 (V "bits_reg") 7))) ;;
             WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16198) (
               IF (BV.ult 32 (BV.add 32 (A "mem" (V "state_ptr" + 25)) (A "mem" (V "state_ptr" + 26))) (BV.add 32 (A "mem" (V "state_ptr" + 27)) (V "copy"))) (
                 "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
                 WHILE (!? (BV.eq 32 (V "copy") 0)) (
                   "mem"⟦V "state_ptr" + 29 + A "mem" (V "state_ptr" + 27)⟧ ::= BV.cast 16 (V "repeat_len") ;;
                   "mem"⟦V "state_ptr" + 27⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 27)) 1 ;;
                   "copy" ::= BV.sub 32 (V "copy") 1)))))) ;;
       WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16198) (
         IF (BV.eq 16 (A "mem" (V "state_ptr" + 29 + 256)) 0) (
           "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
           "mem"⟦V "state_ptr" + 28⟧ ::= V "state_ptr" + 637 ;;
           "mem"⟦V "state_ptr" + 20⟧ ::= A "mem" (V "state_ptr" + 28) ;;
           "mem"⟦V "state_ptr" + 22⟧ ::= BV.lit 32 9 ;;
           "table_ret" ::= CALL "inflate_table" [1, V "state_ptr" + 29, A "mem" (V "state_ptr" + 25), V "state_ptr" + 28, V "state_ptr" + 22, V "state_ptr" + 349] ;;
           IF (V "table_ret" !=? 0) (
             "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
             "mem"⟦V "state_ptr" + 21⟧ ::= A "mem" (V "state_ptr" + 28) ;;
             "mem"⟦V "state_ptr" + 23⟧ ::= BV.lit 32 6 ;;
             "table_ret" ::= CALL "inflate_table" [2, V "state_ptr" + 29 + A "mem" (V "state_ptr" + 25), A "mem" (V "state_ptr" + 26), V "state_ptr" + 28, V "state_ptr" + 23, V "state_ptr" + 349] ;;
             IF (V "table_ret" !=? 0) (
               "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
               "mem"⟦V "state_ptr" + 1⟧ ::= 16199)))))) ;;
    (WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16199) (
       "mem"⟦V "state_ptr" + 1⟧ ::= 16200) ;;
     WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16200) (
       "mem"⟦V "state_ptr" + 4970⟧ ::= BV.lit 32 0 ;;
       (("here_index" ::= BV.cast 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (A "mem" (V "state_ptr" + 22))) 1)) ;;
         "here_addr" ::= A "mem" (V "state_ptr" + 20) + V "here_index" * 3 ;;
         "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
         "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
         "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
        WHILE (BV.ult 32 (V "bits_reg") (V "here_bits") &&? !? (BV.eq 32 (V "have_reg") 0)) (
          ("have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
           "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
           "next_reg" ::= V "next_reg" + 1 ;;
           "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
          "here_index" ::= BV.cast 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (A "mem" (V "state_ptr" + 22))) 1)) ;;
          "here_addr" ::= A "mem" (V "state_ptr" + 20) + V "here_index" * 3 ;;
          "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
          "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
          "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
        WHEN (BV.ult 32 (V "bits_reg") (V "here_bits")) ("leaving" ::= 1)) ;;
       WHEN (V "leaving" ==? 0) (
         WHEN (V "here_op" !=? 0 &&? BV.eq 8 (BV.band 8 (V "here_op") 240) 0) (
           "last_op" ::= V "here_op" ;;
           "last_bits" ::= V "here_bits" ;;
           "last_val" ::= V "here_val" ;;
           (("here_index" ::= BV.add 32 (V "last_val") (BV.lshr 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (BV.add 32 (V "last_bits") (V "last_op"))) 1)) (V "last_bits")) ;;
             "here_addr" ::= A "mem" (V "state_ptr" + 20) + V "here_index" * 3 ;;
             "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
             "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
             "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
            WHILE (BV.ult 32 (V "bits_reg") (BV.add 32 (V "last_bits") (V "here_bits")) &&? !? (BV.eq 32 (V "have_reg") 0)) (
              ("have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
               "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
               "next_reg" ::= V "next_reg" + 1 ;;
               "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
              "here_index" ::= BV.add 32 (V "last_val") (BV.lshr 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (BV.add 32 (V "last_bits") (V "last_op"))) 1)) (V "last_bits")) ;;
              "here_addr" ::= A "mem" (V "state_ptr" + 20) + V "here_index" * 3 ;;
              "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
              "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
              "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
            WHEN (BV.ult 32 (V "bits_reg") (BV.add 32 (V "last_bits") (V "here_bits"))) (
              "leaving" ::= 1)) ;;
           WHEN (V "leaving" ==? 0) (
             ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "last_bits") ;;
              "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "last_bits")) ;;
             "mem"⟦V "state_ptr" + 4970⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 4970)) (V "last_bits"))) ;;
         WHEN (V "leaving" ==? 0) (
           ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "here_bits") ;;
            "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "here_bits")) ;;
           "mem"⟦V "state_ptr" + 4970⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 4970)) (V "here_bits") ;;
           "mem"⟦V "state_ptr" + 17⟧ ::= V "here_val" ;;
           IF (BV.eq 8 (V "here_op") 0) (
             "mem"⟦V "state_ptr" + 1⟧ ::= 16205) (
             IF (!? (BV.eq 8 (BV.band 8 (V "here_op") 32) 0)) (
               "mem"⟦V "state_ptr" + 4970⟧ ::= -1 ;;
               "mem"⟦V "state_ptr" + 1⟧ ::= 16191) (
               IF (!? (BV.eq 8 (BV.band 8 (V "here_op") 64) 0)) (
                 "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
                 "mem"⟦V "state_ptr" + 19⟧ ::= BV.band 8 (V "here_op") 15 ;;
                 "mem"⟦V "state_ptr" + 1⟧ ::= 16201)))))) ;;
     WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16201) (
       "extra_bits" ::= BV.cast 32 (A "mem" (V "state_ptr" + 19)) ;;
       WHEN (!? (BV.eq 32 (V "extra_bits") 0)) (
         (WHILE (BV.ult 32 (V "bits_reg") (V "extra_bits") &&? !? (BV.eq 32 (V "have_reg") 0)) (
            "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
            "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
            "next_reg" ::= V "next_reg" + 1 ;;
            "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
          WHEN (BV.ult 32 (V "bits_reg") (V "extra_bits")) ("leaving" ::= 1)) ;;
         WHEN (V "leaving" ==? 0) (
           "mem"⟦V "state_ptr" + 17⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 17)) (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (V "extra_bits")) 1)) ;;
           ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "extra_bits") ;;
            "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "extra_bits")) ;;
           "mem"⟦V "state_ptr" + 4970⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 4970)) (V "extra_bits"))) ;;
       WHEN (V "leaving" ==? 0) (
         "mem"⟦V "state_ptr" + 4971⟧ ::= A "mem" (V "state_ptr" + 17) ;;
         "mem"⟦V "state_ptr" + 1⟧ ::= 16202))) ;;
    (WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16202) (
       (("here_index" ::= BV.cast 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (A "mem" (V "state_ptr" + 23))) 1)) ;;
         "here_addr" ::= A "mem" (V "state_ptr" + 21) + V "here_index" * 3 ;;
         "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
         "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
         "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
        WHILE (BV.ult 32 (V "bits_reg") (V "here_bits") &&? !? (BV.eq 32 (V "have_reg") 0)) (
          ("have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
           "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
           "next_reg" ::= V "next_reg" + 1 ;;
           "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
          "here_index" ::= BV.cast 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (A "mem" (V "state_ptr" + 23))) 1)) ;;
          "here_addr" ::= A "mem" (V "state_ptr" + 21) + V "here_index" * 3 ;;
          "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
          "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
          "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
        WHEN (BV.ult 32 (V "bits_reg") (V "here_bits")) ("leaving" ::= 1)) ;;
       WHEN (V "leaving" ==? 0) (
         WHEN (V "here_op" !=? 0 &&? BV.eq 8 (BV.band 8 (V "here_op") 240) 0) (
           "last_op" ::= V "here_op" ;;
           "last_bits" ::= V "here_bits" ;;
           "last_val" ::= V "here_val" ;;
           (("here_index" ::= BV.add 32 (V "last_val") (BV.lshr 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (BV.add 32 (V "last_bits") (V "last_op"))) 1)) (V "last_bits")) ;;
             "here_addr" ::= A "mem" (V "state_ptr" + 21) + V "here_index" * 3 ;;
             "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
             "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
             "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
            WHILE (BV.ult 32 (V "bits_reg") (BV.add 32 (V "last_bits") (V "here_bits")) &&? !? (BV.eq 32 (V "have_reg") 0)) (
              ("have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
               "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
               "next_reg" ::= V "next_reg" + 1 ;;
               "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
              "here_index" ::= BV.add 32 (V "last_val") (BV.lshr 32 (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (BV.add 32 (V "last_bits") (V "last_op"))) 1)) (V "last_bits")) ;;
              "here_addr" ::= A "mem" (V "state_ptr" + 21) + V "here_index" * 3 ;;
              "here_op" ::= BV.cast 8 (A "mem" (V "here_addr")) ;;
              "here_bits" ::= BV.cast 8 (A "mem" (V "here_addr" + 1)) ;;
              "here_val" ::= BV.cast 16 (A "mem" (V "here_addr" + 2))) ;;
            WHEN (BV.ult 32 (V "bits_reg") (BV.add 32 (V "last_bits") (V "here_bits"))) (
              "leaving" ::= 1)) ;;
           WHEN (V "leaving" ==? 0) (
             ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "last_bits") ;;
              "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "last_bits")) ;;
             "mem"⟦V "state_ptr" + 4970⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 4970)) (V "last_bits"))) ;;
         WHEN (V "leaving" ==? 0) (
           ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "here_bits") ;;
            "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "here_bits")) ;;
           "mem"⟦V "state_ptr" + 4970⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 4970)) (V "here_bits") ;;
           IF (!? (BV.eq 8 (BV.band 8 (V "here_op") 64) 0)) (
             "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
             "mem"⟦V "state_ptr" + 18⟧ ::= V "here_val" ;;
             "mem"⟦V "state_ptr" + 19⟧ ::= BV.band 8 (V "here_op") 15 ;;
             "mem"⟦V "state_ptr" + 1⟧ ::= 16203)))) ;;
     WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16203) (
       "extra_bits" ::= BV.cast 32 (A "mem" (V "state_ptr" + 19)) ;;
       WHEN (!? (BV.eq 32 (V "extra_bits") 0)) (
         (WHILE (BV.ult 32 (V "bits_reg") (V "extra_bits") &&? !? (BV.eq 32 (V "have_reg") 0)) (
            "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
            "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
            "next_reg" ::= V "next_reg" + 1 ;;
            "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
          WHEN (BV.ult 32 (V "bits_reg") (V "extra_bits")) ("leaving" ::= 1)) ;;
         WHEN (V "leaving" ==? 0) (
           "mem"⟦V "state_ptr" + 18⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 18)) (BV.band 64 (V "hold_reg") (BV.sub 64 (BV.shl 64 1 (V "extra_bits")) 1)) ;;
           ("hold_reg" ::= BV.lshr 64 (V "hold_reg") (V "extra_bits") ;;
            "bits_reg" ::= BV.sub 32 (V "bits_reg") (V "extra_bits")) ;;
           "mem"⟦V "state_ptr" + 4970⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 4970)) (V "extra_bits"))) ;;
       WHEN (V "leaving" ==? 0) ("mem"⟦V "state_ptr" + 1⟧ ::= 16204))) ;;
    WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16204) (
      IF (BV.eq 32 (V "left_reg") 0) (
        "leaving" ::= 1) (
        "copy" ::= BV.sub 32 (V "out_start") (V "left_reg") ;;
        IF (BV.ult 32 (V "copy") (A "mem" (V "state_ptr" + 18))) (
          "copy" ::= BV.sub 32 (A "mem" (V "state_ptr" + 18)) (V "copy") ;;
          IF (BV.ult 32 (A "mem" (V "state_ptr" + 12)) (V "copy") &&? A "mem" (V "state_ptr" + 4969) !=? 0) (
            "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
            IF (BV.ult 32 (A "mem" (V "state_ptr" + 13)) (V "copy")) (
              "copy" ::= BV.sub 32 (V "copy") (A "mem" (V "state_ptr" + 13)) ;;
              "from" ::= A "mem" (V "state_ptr" + 14) + BV.sub 32 (A "mem" (V "state_ptr" + 11)) (V "copy")) (
              "from" ::= A "mem" (V "state_ptr" + 14) + BV.sub 32 (A "mem" (V "state_ptr" + 13)) (V "copy")) ;;
            WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 17)) (V "copy")) (
              "copy" ::= A "mem" (V "state_ptr" + 17)))) (
          "from" ::= V "put" - A "mem" (V "state_ptr" + 18) ;;
          "copy" ::= A "mem" (V "state_ptr" + 17)) ;;
        WHEN (A "mem" (V "state_ptr" + 1) ==? 16204) (
          WHEN (BV.ult 32 (V "left_reg") (V "copy")) ("copy" ::= V "left_reg") ;;
          "left_reg" ::= BV.sub 32 (V "left_reg") (V "copy") ;;
          "mem"⟦V "state_ptr" + 17⟧ ::= BV.sub 32 (A "mem" (V "state_ptr" + 17)) (V "copy") ;;
          WHILE (!? (BV.eq 32 (V "copy") 0)) (
            "mem"⟦V "put"⟧ ::= BV.cast 8 (A "mem" (V "from")) ;;
            "put" ::= V "put" + 1 ;;
            "from" ::= V "from" + 1 ;;
            "copy" ::= BV.sub 32 (V "copy") 1) ;;
          WHEN (BV.eq 32 (A "mem" (V "state_ptr" + 17)) 0) (
            "mem"⟦V "state_ptr" + 1⟧ ::= 16200)))) ;;
    WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16205) (
      IF (BV.eq 32 (V "left_reg") 0) (
        "leaving" ::= 1) (
        "mem"⟦V "put"⟧ ::= BV.cast 8 (A "mem" (V "state_ptr" + 17)) ;;
        "put" ::= V "put" + 1 ;;
        "left_reg" ::= BV.sub 32 (V "left_reg") 1 ;;
        "mem"⟦V "state_ptr" + 1⟧ ::= 16200)) ;;
    WHEN (V "leaving" ==? 0 &&? A "mem" (V "state_ptr" + 1) ==? 16206) (
      WHEN (A "mem" (V "state_ptr" + 3) !=? 0) (
        (WHILE (BV.ult 32 (V "bits_reg") 32 &&? !? (BV.eq 32 (V "have_reg") 0)) (
           "have_reg" ::= BV.sub 32 (V "have_reg") 1 ;;
           "hold_reg" ::= BV.add 64 (V "hold_reg") (BV.shl 64 (BV.cast 8 (A "mem" (V "next_reg"))) (V "bits_reg")) ;;
           "next_reg" ::= V "next_reg" + 1 ;;
           "bits_reg" ::= BV.add 32 (V "bits_reg") 8) ;;
         WHEN (BV.ult 32 (V "bits_reg") 32) ("leaving" ::= 1)) ;;
        WHEN (V "leaving" ==? 0) (
          ("produced" ::= BV.sub 32 (V "out_start") (V "left_reg") ;;
           "mem"⟦V "strm" + 5⟧ ::= BV.add 64 (A "mem" (V "strm" + 5)) (V "produced") ;;
           "mem"⟦V "state_ptr" + 8⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 8)) (V "produced")) ;;
          WHEN (!? (BV.eq 32 (BV.band 32 (A "mem" (V "state_ptr" + 3)) 4) 0) &&? !? (BV.eq 32 (V "produced") 0)) (
            "checksum" ::= CALL "adler32" [A "mem" (V "state_ptr" + 7), V "put" - V "produced", V "produced"] ;;
            "mem"⟦V "strm" + 12⟧ ::= V "checksum" ;;
            "mem"⟦V "state_ptr" + 7⟧ ::= V "checksum") ;;
          "out_start" ::= V "left_reg" ;;
          IF (!? (BV.eq 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "hold_reg") 255) 24) (BV.shl 32 (BV.band 32 (V "hold_reg") 65280) 8)) (BV.bor 32 (BV.band 32 (BV.lshr 32 (V "hold_reg") 8) 65280) (BV.band 32 (BV.lshr 32 (V "hold_reg") 24) 255))) (A "mem" (V "state_ptr" + 7)))) (
            "mem"⟦V "state_ptr" + 1⟧ ::= 16209) (
            ("hold_reg" ::= BV.lit 64 0 ;;
             "bits_reg" ::= BV.lit 32 0) ;;
            "mem"⟦V "state_ptr" + 1⟧ ::= 16208))) ;;
      WHEN (A "mem" (V "state_ptr" + 3) ==? 0) ("mem"⟦V "state_ptr" + 1⟧ ::= 16208)) ;;
    WHEN (A "mem" (V "state_ptr" + 1) ==? 16208) (
      "ret" ::= 1 ;;
      "leaving" ::= 1) ;;
    WHEN (A "mem" (V "state_ptr" + 1) ==? 16209) (
      "ret" ::= (Expr.lit (-3)) ;;
      "leaving" ::= 1) ;;
    WHEN (A "mem" (V "state_ptr" + 1) ==? 16210) (
      "ret" ::= (Expr.lit (-4)) ;;
      "leaving" ::= 1) ;;
    WHEN (A "mem" (V "state_ptr" + 1) ==? 16211) (
      "ret" ::= (Expr.lit (-2)) ;;
      "leaving" ::= 1)) ;;
  ((("mem"⟦V "strm" + 3⟧ ::= V "put" ;;
     "mem"⟦V "strm" + 4⟧ ::= V "left_reg" ;;
     "mem"⟦V "strm" + 0⟧ ::= V "next_reg" ;;
     "mem"⟦V "strm" + 1⟧ ::= V "have_reg" ;;
     "mem"⟦V "state_ptr" + 15⟧ ::= V "hold_reg" ;;
     "mem"⟦V "state_ptr" + 16⟧ ::= V "bits_reg") ;;
    WHEN (A "mem" (V "state_ptr" + 11) !=? 0 ||? !? (BV.eq 32 (V "out_start") (A "mem" (V "strm" + 4))) &&? A "mem" (V "state_ptr" + 1) <? 16209 &&? (A "mem" (V "state_ptr" + 1) <? 16206 ||? V "flush" !=? 4)) (
      "window_ret" ::= CALL "updatewindow" [V "strm", A "mem" (V "strm" + 3), BV.sub 32 (V "out_start") (A "mem" (V "strm" + 4))] ;;
      WHEN (V "window_ret" !=? 0) (
        "mem"⟦V "state_ptr" + 1⟧ ::= 16210 ;;
        RETURN (Expr.lit (-4))))) ;;
   ("consumed" ::= BV.sub 32 (V "in_start") (A "mem" (V "strm" + 1)) ;;
    "produced" ::= BV.sub 32 (V "out_start") (A "mem" (V "strm" + 4)) ;;
    "mem"⟦V "strm" + 2⟧ ::= BV.add 64 (A "mem" (V "strm" + 2)) (V "consumed") ;;
    "mem"⟦V "strm" + 5⟧ ::= BV.add 64 (A "mem" (V "strm" + 5)) (V "produced") ;;
    "mem"⟦V "state_ptr" + 8⟧ ::= BV.add 64 (A "mem" (V "state_ptr" + 8)) (V "produced") ;;
    WHEN (!? (BV.eq 32 (BV.band 32 (A "mem" (V "state_ptr" + 3)) 4) 0) &&? !? (BV.eq 32 (V "produced") 0)) (
      "checksum" ::= CALL "adler32" [A "mem" (V "state_ptr" + 7), A "mem" (V "strm" + 3) - V "produced", V "produced"] ;;
      "mem"⟦V "strm" + 12⟧ ::= V "checksum" ;;
      "mem"⟦V "state_ptr" + 7⟧ ::= V "checksum")) ;;
   "data_type_value" ::= BV.cast 32 (A "mem" (V "state_ptr" + 16)) ;;
   WHEN (A "mem" (V "state_ptr" + 2) !=? 0) (
     "data_type_value" ::= BV.add 32 (V "data_type_value") 64) ;;
   WHEN (A "mem" (V "state_ptr" + 1) ==? 16191) (
     "data_type_value" ::= BV.add 32 (V "data_type_value") 128) ;;
   WHEN (A "mem" (V "state_ptr" + 1) ==? 16199 ||? A "mem" (V "state_ptr" + 1) ==? 16194) (
     "data_type_value" ::= BV.add 32 (V "data_type_value") 256) ;;
   "mem"⟦V "strm" + 11⟧ ::= V "data_type_value") ;;
  WHEN ((BV.eq 32 (V "consumed") 0 &&? BV.eq 32 (V "produced") 0 ||? V "flush" ==? 4) &&? V "ret" ==? 0) (
    "ret" ::= (Expr.lit (-5))) ;;
  RETURN (V "ret")

def inflate : Proc :=
  proc ["strm", "flush"] [("checked" : Var), ("state_ptr" : Var), ("put" : Var), ("left_reg" : Var), ("next_reg" : Var), ("have_reg" : Var), ("hold_reg" : Var), ("bits_reg" : Var), ("in_start" : Var), ("out_start" : Var), ("copy" : Var), ("len" : Var), ("ret" : Var), ("leaving" : Var), ("drop_count" : Var), ("block_type" : Var), ("checksum" : Var), ("produced" : Var), ("consumed" : Var), ("window_ret" : Var), ("data_type_value" : Var), ("here_index" : Var), ("here_addr" : Var), ("here_op" : Var), ("here_bits" : Var), ("here_val" : Var), ("last_op" : Var), ("last_bits" : Var), ("last_val" : Var), ("extra_bits" : Var), ("from" : Var), ("lens_index" : Var), ("table_ret" : Var), ("repeat_len" : Var)] inflateBody

def fixedtablesBody : Cmd :=
  "fixed_ptr" ::= V "state_ptr" + 637 ;;
  "next_ref" ::= V "state_ptr" + 347 ;;
  "bits_ref" ::= V "state_ptr" + 348 ;;
  "sym" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "sym") 144) (
    "mem"⟦V "state_ptr" + 29 + V "sym"⟧ ::= BV.lit 16 8 ;;
    "sym" ::= BV.add 32 (V "sym") 1) ;;
  WHILE (BV.ult 32 (V "sym") 256) (
    "mem"⟦V "state_ptr" + 29 + V "sym"⟧ ::= BV.lit 16 9 ;;
    "sym" ::= BV.add 32 (V "sym") 1) ;;
  WHILE (BV.ult 32 (V "sym") 280) (
    "mem"⟦V "state_ptr" + 29 + V "sym"⟧ ::= BV.lit 16 7 ;;
    "sym" ::= BV.add 32 (V "sym") 1) ;;
  WHILE (BV.ult 32 (V "sym") 288) (
    "mem"⟦V "state_ptr" + 29 + V "sym"⟧ ::= BV.lit 16 8 ;;
    "sym" ::= BV.add 32 (V "sym") 1) ;;
  "mem"⟦V "next_ref"⟧ ::= V "fixed_ptr" ;;
  "mem"⟦V "bits_ref"⟧ ::= BV.lit 32 9 ;;
  "ret" ::= CALL "inflate_table" [1, V "state_ptr" + 29, 288, V "next_ref", V "bits_ref", V "state_ptr" + 349] ;;
  WHEN (V "ret" !=? 0) FAIL ;;
  "mem"⟦V "state_ptr" + 20⟧ ::= V "fixed_ptr" ;;
  "mem"⟦V "state_ptr" + 22⟧ ::= BV.lit 32 9 ;;
  "dist_ptr" ::= A "mem" (V "next_ref") ;;
  "sym" ::= BV.lit 32 0 ;;
  WHILE (BV.ult 32 (V "sym") 32) (
    "mem"⟦V "state_ptr" + 29 + V "sym"⟧ ::= BV.lit 16 5 ;;
    "sym" ::= BV.add 32 (V "sym") 1) ;;
  "mem"⟦V "bits_ref"⟧ ::= BV.lit 32 5 ;;
  "ret" ::= CALL "inflate_table" [2, V "state_ptr" + 29, 32, V "next_ref", V "bits_ref", V "state_ptr" + 349] ;;
  WHEN (V "ret" !=? 0) FAIL ;;
  "mem"⟦V "state_ptr" + 21⟧ ::= V "dist_ptr" ;;
  "mem"⟦V "state_ptr" + 23⟧ ::= BV.lit 32 5

def fixedtables : Proc :=
  proc ["state_ptr"] ["sym", "bits_ref", "next_ref", "fixed_ptr", "dist_ptr", "ret"] fixedtablesBody

def inflate_tableBody : Cmd :=
  ("arena_mark" ::= G "heap_top" ;;
   "count" ::= CALL "arena_alloc" [16] ;;
   "offs" ::= CALL "arena_alloc" [16] ;;
   WHEN (V "count" <? 0 ||? V "offs" <? 0) FAIL ;;
   ("len" ::= BV.lit 32 0 ;;
    WHILE (BV.ule 32 (V "len") 15) (
      "mem"⟦V "count" + V "len"⟧ ::= BV.lit 16 0 ;;
      "len" ::= BV.add 32 (V "len") 1)) ;;
   "sym" ::= BV.lit 32 0 ;;
   WHILE (BV.ult 32 (V "sym") (V "codes")) (
     "index" ::= BV.cast 16 (A "mem" (V "lens" + V "sym")) ;;
     "mem"⟦V "count" + V "index"⟧ ::= BV.add 16 (A "mem" (V "count" + V "index")) 1 ;;
     "sym" ::= BV.add 32 (V "sym") 1)) ;;
  ("root" ::= BV.cast 32 (A "mem" (V "bits_ptr")) ;;
   ("max" ::= BV.lit 32 15 ;;
    WHILE (BV.ule 32 1 (V "max") &&? BV.eq 16 (A "mem" (V "count" + V "max")) 0) (
      "max" ::= BV.sub 32 (V "max") 1)) ;;
   WHEN (BV.ult 32 (V "max") (V "root")) ("root" ::= V "max") ;;
   WHEN (BV.eq 32 (V "max") 0) (
     "next_ptr" ::= A "mem" (V "table") ;;
     ("mem"⟦V "next_ptr" + 0 * 3⟧ ::= BV.cast 8 64 ;;
      "mem"⟦V "next_ptr" + 0 * 3 + 1⟧ ::= BV.cast 8 1 ;;
      "mem"⟦V "next_ptr" + 0 * 3 + 2⟧ ::= BV.cast 16 0) ;;
     ("mem"⟦V "next_ptr" + 1 * 3⟧ ::= BV.cast 8 64 ;;
      "mem"⟦V "next_ptr" + 1 * 3 + 1⟧ ::= BV.cast 8 1 ;;
      "mem"⟦V "next_ptr" + 1 * 3 + 2⟧ ::= BV.cast 16 0) ;;
     "mem"⟦V "table"⟧ ::= V "next_ptr" + 6 ;;
     "mem"⟦V "bits_ptr"⟧ ::= BV.lit 32 1 ;;
     G "heap_top" ::= V "arena_mark" ;;
     RETURN 0) ;;
   ("min" ::= BV.lit 32 1 ;;
    WHILE (BV.ult 32 (V "min") (V "max") &&? BV.eq 16 (A "mem" (V "count" + V "min")) 0) (
      "min" ::= BV.add 32 (V "min") 1)) ;;
   WHEN (BV.ult 32 (V "root") (V "min")) ("root" ::= V "min") ;;
   ("left" ::= 1 ;;
    "len" ::= BV.lit 32 1 ;;
    WHILE (BV.ule 32 (V "len") 15) (
      "left" ::= V "left" * 2 ;;
      "left" ::= V "left" - A "mem" (V "count" + V "len") ;;
      WHEN (V "left" <? 0) (
        G "heap_top" ::= V "arena_mark" ;;
        RETURN (-1)) ;;
      "len" ::= BV.add 32 (V "len") 1)) ;;
   WHEN (V "left" >? 0 &&? (V "type" ==? 0 ||? !? (BV.eq 32 (V "max") 1))) (
     G "heap_top" ::= V "arena_mark" ;;
     RETURN (-1))) ;;
  (("mem"⟦V "offs" + 1⟧ ::= BV.lit 16 0 ;;
    "len" ::= BV.lit 32 1 ;;
    WHILE (BV.ult 32 (V "len") 15) (
      "mem"⟦V "offs" + V "len" + 1⟧ ::= BV.add 16 (A "mem" (V "offs" + V "len")) (A "mem" (V "count" + V "len")) ;;
      "len" ::= BV.add 32 (V "len") 1)) ;;
   "sym" ::= BV.lit 32 0 ;;
   WHILE (BV.ult 32 (V "sym") (V "codes")) (
     "len" ::= BV.cast 16 (A "mem" (V "lens" + V "sym")) ;;
     WHEN (!? (BV.eq 16 (V "len") 0)) (
       "index" ::= BV.cast 16 (A "mem" (V "offs" + V "len")) ;;
       "mem"⟦V "work" + V "index"⟧ ::= BV.cast 16 (V "sym") ;;
       "mem"⟦V "offs" + V "len"⟧ ::= BV.add 16 (V "index") 1) ;;
     "sym" ::= BV.add 32 (V "sym") 1)) ;;
  (IF (V "type" ==? 0) (
     "base_ptr" ::= V "work" ;;
     "extra_ptr" ::= V "work" ;;
     "match" ::= BV.lit 32 20) (
     IF (V "type" ==? 1) (
       "base_ptr" ::= 1 ;;
       "extra_ptr" ::= 32 ;;
       "match" ::= BV.lit 32 257) (
       "base_ptr" ::= 63 ;;
       "extra_ptr" ::= 95 ;;
       "match" ::= BV.lit 32 0)) ;;
   "huff" ::= BV.lit 32 0 ;;
   "sym" ::= BV.lit 32 0 ;;
   "len" ::= V "min" ;;
   "next_ptr" ::= A "mem" (V "table") ;;
   "curr" ::= V "root" ;;
   "drop" ::= BV.lit 32 0 ;;
   "low" ::= BV.lit 32 (-1) ;;
   "used" ::= BV.shl 32 1 (V "root") ;;
   "mask" ::= BV.sub 32 (V "used") 1 ;;
   WHEN (V "type" ==? 1 &&? BV.ult 32 852 (V "used") ||? V "type" ==? 2 &&? BV.ult 32 592 (V "used")) (
     G "heap_top" ::= V "arena_mark" ;;
     RETURN 1)) ;;
  ("done" ::= 0 ;;
   WHILE (V "done" ==? 0) (
     ("here_bits" ::= BV.cast 8 (BV.sub 32 (V "len") (V "drop")) ;;
      "work_sym" ::= BV.cast 16 (A "mem" (V "work" + V "sym")) ;;
      IF (BV.ult 32 (BV.add 32 (V "work_sym") 1) (V "match")) (
        "here_op" ::= BV.lit 8 0 ;;
        "here_val" ::= V "work_sym") (
        IF (BV.ule 32 (V "match") (V "work_sym")) (
          "index" ::= BV.sub 32 (V "work_sym") (V "match") ;;
          "here_op" ::= BV.cast 8 (A "mem" (V "extra_ptr" + V "index")) ;;
          "here_val" ::= BV.cast 16 (A "mem" (V "base_ptr" + V "index"))) (
          "here_op" ::= BV.lit 8 96 ;;
          "here_val" ::= BV.lit 16 0))) ;;
     ("incr" ::= BV.shl 32 1 (BV.sub 32 (V "len") (V "drop")) ;;
      "fill" ::= BV.shl 32 1 (V "curr") ;;
      "min" ::= V "fill" ;;
      WHILE (!? (BV.eq 32 (V "fill") 0)) (
        "fill" ::= BV.sub 32 (V "fill") (V "incr") ;;
        "mem"⟦V "next_ptr" + BV.add 32 (BV.lshr 32 (V "huff") (V "drop")) (V "fill") * 3⟧ ::= BV.cast 8 (V "here_op") ;;
        "mem"⟦V "next_ptr" + BV.add 32 (BV.lshr 32 (V "huff") (V "drop")) (V "fill") * 3 + 1⟧ ::= BV.cast 8 (V "here_bits") ;;
        "mem"⟦V "next_ptr" + BV.add 32 (BV.lshr 32 (V "huff") (V "drop")) (V "fill") * 3 + 2⟧ ::= BV.cast 16 (V "here_val"))) ;;
     ("incr" ::= BV.shl 32 1 (BV.sub 32 (V "len") 1) ;;
      WHILE (!? (BV.eq 32 (BV.band 32 (V "huff") (V "incr")) 0)) (
        "incr" ::= BV.lshr 32 (V "incr") 1) ;;
      IF (!? (BV.eq 32 (V "incr") 0)) (
        "huff" ::= BV.band 32 (V "huff") (BV.sub 32 (V "incr") 1) ;;
        "huff" ::= BV.add 32 (V "huff") (V "incr")) (
        "huff" ::= BV.lit 32 0)) ;;
     ("sym" ::= BV.add 32 (V "sym") 1 ;;
      "mem"⟦V "count" + V "len"⟧ ::= BV.sub 16 (A "mem" (V "count" + V "len")) 1 ;;
      WHEN (BV.eq 16 (A "mem" (V "count" + V "len")) 0) (
        IF (BV.eq 32 (V "len") (V "max")) (
          "done" ::= 1) (
          "len" ::= BV.cast 32 (A "mem" (V "lens" + A "mem" (V "work" + V "sym")))))) ;;
     WHEN (V "done" ==? 0 &&? BV.ult 32 (V "root") (V "len") &&? !? (BV.eq 32 (BV.band 32 (V "huff") (V "mask")) (V "low"))) (
       WHEN (BV.eq 32 (V "drop") 0) ("drop" ::= V "root") ;;
       "next_ptr" ::= V "next_ptr" + V "min" * 3 ;;
       "curr" ::= BV.sub 32 (V "len") (V "drop") ;;
       "left" ::= BV.shl 32 1 (V "curr") ;;
       ("sub_done" ::= 0 ;;
        WHILE (V "sub_done" ==? 0 &&? BV.ult 32 (BV.add 32 (V "curr") (V "drop")) (V "max")) (
          "left" ::= V "left" - A "mem" (V "count" + BV.add 32 (V "curr") (V "drop")) ;;
          IF (V "left" <=? 0) (
            "sub_done" ::= 1) (
            "curr" ::= BV.add 32 (V "curr") 1 ;;
            "left" ::= V "left" * 2))) ;;
       "used" ::= BV.add 32 (V "used") (BV.shl 32 1 (V "curr")) ;;
       WHEN (V "type" ==? 1 &&? BV.ult 32 852 (V "used") ||? V "type" ==? 2 &&? BV.ult 32 592 (V "used")) (
         G "heap_top" ::= V "arena_mark" ;;
         RETURN 1) ;;
       "low" ::= BV.band 32 (V "huff") (V "mask") ;;
       "mem"⟦A "mem" (V "table") + V "low" * 3⟧ ::= BV.cast 8 (V "curr") ;;
       "mem"⟦A "mem" (V "table") + V "low" * 3 + 1⟧ ::= BV.cast 8 (V "root") ;;
       "mem"⟦A "mem" (V "table") + V "low" * 3 + 2⟧ ::= BV.cast 16 ((V "next_ptr" - A "mem" (V "table")) / 3)))) ;;
  WHEN (!? (BV.eq 32 (V "huff") 0)) (
    "mem"⟦V "next_ptr" + V "huff" * 3⟧ ::= BV.cast 8 64 ;;
    "mem"⟦V "next_ptr" + V "huff" * 3 + 1⟧ ::= BV.cast 8 (BV.sub 32 (V "len") (V "drop")) ;;
    "mem"⟦V "next_ptr" + V "huff" * 3 + 2⟧ ::= BV.cast 16 0) ;;
  "mem"⟦V "table"⟧ ::= A "mem" (V "table") + V "used" * 3 ;;
  "mem"⟦V "bits_ptr"⟧ ::= V "root" ;;
  G "heap_top" ::= V "arena_mark" ;;
  RETURN 0

def inflate_table : Proc :=
  proc ["type", "lens", "codes", "table", "bits_ptr", "work"] [("len" : Var), ("sym" : Var), ("min" : Var), ("max" : Var), ("root" : Var), ("curr" : Var), ("drop" : Var), ("left" : Var), ("used" : Var), ("huff" : Var), ("incr" : Var), ("fill" : Var), ("low" : Var), ("mask" : Var), ("here_op" : Var), ("here_bits" : Var), ("here_val" : Var), ("next_ptr" : Var), ("base_ptr" : Var), ("extra_ptr" : Var), ("match" : Var), ("count" : Var), ("offs" : Var), ("index" : Var), ("work_sym" : Var), ("done" : Var), ("sub_done" : Var), ("arena_mark" : Var)] inflate_tableBody

def updatewindowBody : Cmd :=
  ("state_ptr" ::= A "mem" (V "strm" + 7) ;;
   "window_ptr" ::= A "mem" (V "state_ptr" + 14)) ;;
  WHEN (V "window_ptr" ==? 0) (
    "allocated" ::= CALL "arena_alloc" [BV.shl 32 1 (A "mem" (V "state_ptr" + 10))] ;;
    WHEN (V "allocated" <? 0) (RETURN 1) ;;
    "window_ptr" ::= V "allocated" ;;
    "mem"⟦V "state_ptr" + 14⟧ ::= V "window_ptr") ;;
  WHEN (BV.eq 32 (A "mem" (V "state_ptr" + 11)) 0) (
    "mem"⟦V "state_ptr" + 11⟧ ::= BV.shl 32 1 (A "mem" (V "state_ptr" + 10)) ;;
    "mem"⟦V "state_ptr" + 13⟧ ::= BV.lit 32 0 ;;
    "mem"⟦V "state_ptr" + 12⟧ ::= BV.lit 32 0) ;;
  IF (BV.ule 32 (A "mem" (V "state_ptr" + 11)) (V "copy")) (
    CALL "zmemcpy" [V "window_ptr", V "end_ptr" - A "mem" (V "state_ptr" + 11), A "mem" (V "state_ptr" + 11)] ;;
    "mem"⟦V "state_ptr" + 13⟧ ::= BV.lit 32 0 ;;
    "mem"⟦V "state_ptr" + 12⟧ ::= A "mem" (V "state_ptr" + 11)) (
    "dist" ::= BV.sub 32 (A "mem" (V "state_ptr" + 11)) (A "mem" (V "state_ptr" + 13)) ;;
    WHEN (BV.ult 32 (V "copy") (V "dist")) ("dist" ::= V "copy") ;;
    CALL "zmemcpy" [V "window_ptr" + A "mem" (V "state_ptr" + 13), V "end_ptr" - V "copy", V "dist"] ;;
    "copy" ::= BV.sub 32 (V "copy") (V "dist") ;;
    IF (!? (BV.eq 32 (V "copy") 0)) (
      CALL "zmemcpy" [V "window_ptr", V "end_ptr" - V "copy", V "copy"] ;;
      "mem"⟦V "state_ptr" + 13⟧ ::= V "copy" ;;
      "mem"⟦V "state_ptr" + 12⟧ ::= A "mem" (V "state_ptr" + 11)) (
      "mem"⟦V "state_ptr" + 13⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 13)) (V "dist") ;;
      WHEN (BV.eq 32 (A "mem" (V "state_ptr" + 13)) (A "mem" (V "state_ptr" + 11))) (
        "mem"⟦V "state_ptr" + 13⟧ ::= BV.lit 32 0) ;;
      WHEN (BV.ult 32 (A "mem" (V "state_ptr" + 12)) (A "mem" (V "state_ptr" + 11))) (
        "mem"⟦V "state_ptr" + 12⟧ ::= BV.add 32 (A "mem" (V "state_ptr" + 12)) (V "dist")))) ;;
  RETURN 0

def updatewindow : Proc :=
  proc ["strm", "end_ptr", "copy"] ["state_ptr", "dist", "window_ptr", "allocated"] updatewindowBody

def inflateStateCheckBody : Cmd :=
  WHEN (V "strm" ==? 0) (RETURN 1) ;;
  WHEN (A "mem" (V "strm" + 8) ==? 0 ||? A "mem" (V "strm" + 9) ==? 0) (RETURN 1) ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  WHEN (V "state_ptr" ==? 0 ||? A "mem" (V "state_ptr" + 0) !=? V "strm" ||? A "mem" (V "state_ptr" + 1) <? 16180 ||? A "mem" (V "state_ptr" + 1) >? 16211) (
    RETURN 1) ;;
  RETURN 0

def inflateStateCheck : Proc :=
  proc ["strm"] ["state_ptr"] inflateStateCheckBody

def inflateResetKeepBody : Cmd :=
  "checked" ::= CALL "inflateStateCheck" [V "strm"] ;;
  WHEN (V "checked" !=? 0) (RETURN (Expr.lit (-2))) ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  ("mem"⟦V "strm" + 2⟧ ::= BV.lit 64 0 ;;
   "mem"⟦V "strm" + 5⟧ ::= BV.lit 64 0 ;;
   "mem"⟦V "state_ptr" + 8⟧ ::= BV.lit 64 0 ;;
   "mem"⟦V "strm" + 6⟧ ::= 0 ;;
   WHEN (A "mem" (V "state_ptr" + 3) !=? 0) (
     "mem"⟦V "strm" + 12⟧ ::= BV.band 32 (A "mem" (V "state_ptr" + 3)) 1) ;;
   "mem"⟦V "state_ptr" + 1⟧ ::= 16180 ;;
   "mem"⟦V "state_ptr" + 2⟧ ::= 0 ;;
   "mem"⟦V "state_ptr" + 4⟧ ::= 0 ;;
   "mem"⟦V "state_ptr" + 5⟧ ::= -1 ;;
   "mem"⟦V "state_ptr" + 6⟧ ::= BV.lit 32 32768 ;;
   "mem"⟦V "state_ptr" + 9⟧ ::= 0 ;;
   "mem"⟦V "state_ptr" + 15⟧ ::= BV.lit 64 0 ;;
   "mem"⟦V "state_ptr" + 16⟧ ::= BV.lit 32 0 ;;
   "mem"⟦V "state_ptr" + 20⟧ ::= V "state_ptr" + 637 ;;
   "mem"⟦V "state_ptr" + 21⟧ ::= V "state_ptr" + 637 ;;
   "mem"⟦V "state_ptr" + 28⟧ ::= V "state_ptr" + 637 ;;
   "mem"⟦V "state_ptr" + 4969⟧ ::= 1 ;;
   "mem"⟦V "state_ptr" + 4970⟧ ::= -1) ;;
  RETURN 0

def inflateResetKeep : Proc :=
  proc ["strm"] ["checked", "state_ptr"] inflateResetKeepBody

def inflateResetBody : Cmd :=
  "checked" ::= CALL "inflateStateCheck" [V "strm"] ;;
  WHEN (V "checked" !=? 0) (RETURN (Expr.lit (-2))) ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  "mem"⟦V "state_ptr" + 11⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "state_ptr" + 12⟧ ::= BV.lit 32 0 ;;
  "mem"⟦V "state_ptr" + 13⟧ ::= BV.lit 32 0 ;;
  "ret" ::= CALL "inflateResetKeep" [V "strm"] ;;
  RETURN (V "ret")

def inflateReset : Proc :=
  proc ["strm"] ["checked", "state_ptr", "ret"] inflateResetBody

def inflateReset2Body : Cmd :=
  "checked" ::= CALL "inflateStateCheck" [V "strm"] ;;
  WHEN (V "checked" !=? 0) (RETURN (Expr.lit (-2))) ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  IF (V "windowBits" <? 0) (
    WHEN (V "windowBits" <? -15) (RETURN (Expr.lit (-2))) ;;
    "wrap_value" ::= 0 ;;
    "windowBits" ::= -V "windowBits") (
    "wrap_value" ::= V "windowBits" / 16 + 5 ;;
    WHEN (V "windowBits" <? 48) ("windowBits" ::= BV.band 32 (V "windowBits") 15)) ;;
  WHEN (V "windowBits" !=? 0 &&? (V "windowBits" <? 8 ||? V "windowBits" >? 15)) (
    RETURN (Expr.lit (-2))) ;;
  WHEN (A "mem" (V "state_ptr" + 14) !=? 0 &&? !? (BV.eq 32 (A "mem" (V "state_ptr" + 10)) (V "windowBits"))) (
    "mem"⟦V "state_ptr" + 14⟧ ::= 0) ;;
  "mem"⟦V "state_ptr" + 3⟧ ::= V "wrap_value" ;;
  "mem"⟦V "state_ptr" + 10⟧ ::= BV.cast 32 (V "windowBits") ;;
  "ret" ::= CALL "inflateReset" [V "strm"] ;;
  RETURN (V "ret")

def inflateReset2 : Proc :=
  proc ["strm", "windowBits"] ["checked", "state_ptr", "wrap_value", "ret"] inflateReset2Body

def inflateInit2Body : Cmd :=
  WHEN (V "version" ==? 0 ||? !? (BV.eq 8 (A "mem" (V "version")) 49) ||? V "stream_size" !=? 14) (
    RETURN (Expr.lit (-6))) ;;
  WHEN (V "strm" ==? 0) (RETURN (Expr.lit (-2))) ;;
  "mem"⟦V "strm" + 6⟧ ::= 0 ;;
  WHEN (A "mem" (V "strm" + 8) ==? 0) (
    "mem"⟦V "strm" + 8⟧ ::= 1 ;;
    "mem"⟦V "strm" + 10⟧ ::= 0) ;;
  WHEN (A "mem" (V "strm" + 9) ==? 0) ("mem"⟦V "strm" + 9⟧ ::= 1) ;;
  "state_ptr" ::= CALL "arena_alloc" [4972] ;;
  WHEN (V "state_ptr" <? 0) (RETURN (Expr.lit (-4))) ;;
  "mem"⟦V "strm" + 7⟧ ::= V "state_ptr" ;;
  "mem"⟦V "state_ptr" + 0⟧ ::= V "strm" ;;
  "mem"⟦V "state_ptr" + 14⟧ ::= 0 ;;
  "mem"⟦V "state_ptr" + 1⟧ ::= 16180 ;;
  "ret" ::= CALL "inflateReset2" [V "strm", V "windowBits"] ;;
  WHEN (V "ret" !=? 0) ("mem"⟦V "strm" + 7⟧ ::= 0) ;;
  RETURN (V "ret")

def inflateInit2 : Proc :=
  proc ["strm", "windowBits", "version", "stream_size"] ["ret", "state_ptr"] inflateInit2Body

def inflateInitBody : Cmd :=
  "ret" ::= CALL "inflateInit2" [V "strm", 15, V "version", V "stream_size"] ;;
  RETURN (V "ret")

def inflateInit : Proc :=
  proc ["strm", "version", "stream_size"] ["ret"] inflateInitBody

def inflateEndBody : Cmd :=
  "checked" ::= CALL "inflateStateCheck" [V "strm"] ;;
  WHEN (V "checked" !=? 0) (RETURN (Expr.lit (-2))) ;;
  "state_ptr" ::= A "mem" (V "strm" + 7) ;;
  WHEN (A "mem" (V "state_ptr" + 14) !=? 0) SKIP ;;
  "mem"⟦V "strm" + 7⟧ ::= 0 ;;
  RETURN 0

/-- `inflateEnd`, source: `inflate.c:1266-1276`. Arena-backed frees have no individual action; clearing `strm->state` preserves the observable C effect. -/
def inflateEnd : Proc :=
  proc ["strm"] ["checked", "state_ptr"] inflateEndBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  (("compressBound" : PName), compressBound),
  (("compress2" : PName), compress2),
  (("compress" : PName), compress),
  (("deflate_stored" : PName), deflate_stored),
  (("deflate" : PName), deflate),
  (("deflate_rle" : PName), deflate_rle),
  (("deflate_huff" : PName), deflate_huff),
  (("flush_pending" : PName), flush_pending),
  (("put_short_msb" : PName), put_short_msb),
  (("read_buf" : PName), read_buf),
  (("slide_hash" : PName), slide_hash),
  (("fill_window" : PName), fill_window),
  (("deflateStateCheck" : PName), deflateStateCheck),
  (("lm_init" : PName), lm_init),
  (("deflateResetKeep" : PName), deflateResetKeep),
  (("deflateReset" : PName), deflateReset),
  (("deflateInit2" : PName), deflateInit2),
  (("deflateInit" : PName), deflateInit),
  (("deflateEnd" : PName), deflateEnd),
  (("put_byte" : PName), put_byte),
  (("put_short" : PName), put_short),
  (("send_bits" : PName), send_bits),
  (("bi_windup" : PName), bi_windup),
  (("tr_flush_bits" : PName), tr_flush_bits),
  (("tr_stored_block" : PName), tr_stored_block),
  (("init_block" : PName), init_block),
  (("tr_init_stored" : PName), tr_init_stored),
  (("zmemcpy" : PName), zmemcpy),
  (("zmemcmp" : PName), zmemcmp),
  (("zmemzero" : PName), zmemzero),
  (("adler32_z" : PName), adler32_z),
  (("adler32" : PName), adler32),
  (("arena_reset" : PName), Memory.arena_reset),
  (("arena_alloc" : PName), Memory.arena_alloc),
  (("tr_flush_block" : PName), tr_flush_block),
  (("scan_tree" : PName), scan_tree),
  (("send_code" : PName), send_code),
  (("send_tree" : PName), send_tree),
  (("build_bl_tree" : PName), build_bl_tree),
  (("send_all_trees" : PName), send_all_trees),
  (("compress_dynamic_block" : PName), compress_dynamic_block),
  (("pqdownheap" : PName), pqdownheap),
  (("gen_codes" : PName), gen_codes),
  (("gen_bitlen" : PName), gen_bitlen),
  (("build_tree" : PName), build_tree),
  (("bi_reverse" : PName), bi_reverse),
  (("static_literal_bits" : PName), static_literal_bits),
  (("static_literal_code" : PName), static_literal_code),
  (("length_extra" : PName), length_extra),
  (("distance_extra" : PName), distance_extra),
  (("length_base" : PName), length_base),
  (("distance_base" : PName), distance_base),
  (("compress_fixed_block" : PName), compress_fixed_block),
  (("tr_flush_fixed_block" : PName), tr_flush_fixed_block),
  (("length_code" : PName), length_code),
  (("distance_code" : PName), distance_code),
  (("tr_tally" : PName), tr_tally),
  (("deflate_slow" : PName), deflate_slow),
  (("insert_string" : PName), insert_string),
  (("deflate_fast" : PName), deflate_fast),
  (("longest_match" : PName), longest_match),
  (("uncompress2" : PName), uncompress2),
  (("uncompress" : PName), uncompress),
  (("inflate" : PName), inflate),
  (("fixedtables" : PName), fixedtables),
  (("inflate_table" : PName), inflate_table),
  (("updatewindow" : PName), updatewindow),
  (("inflateStateCheck" : PName), inflateStateCheck),
  (("inflateResetKeep" : PName), inflateResetKeep),
  (("inflateReset" : PName), inflateReset),
  (("inflateReset2" : PName), inflateReset2),
  (("inflateInit2" : PName), inflateInit2),
  (("inflateInit" : PName), inflateInit),
  (("inflateEnd" : PName), inflateEnd)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap", "heap_top", "rt_arena_base", "rt_source", "rt_source_len", "rt_compressed", "rt_compressed_cap", "rt_output", "rt_output_cap", "rt_dest_len_ptr", "rt_source_len_ptr", "rt_compress_status", "rt_uncompress_status", "rt_compressed_len", "rt_output_len"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

def roundTripProgramMain : Cmd :=
  CALL "arena_reset" [G "rt_arena_base"] ;;
  "mem"⟦G "rt_dest_len_ptr"⟧ ::= BV.cast 64 (G "rt_compressed_cap") ;;
  ("rv" ::= CALL "compress2" [G "rt_compressed", G "rt_dest_len_ptr", G "rt_source", G "rt_source_len", Expr.lit (-1)] ;;
   G "rt_compress_status" ::= V "rv") ;;
  WHEN (G "rt_compress_status" !=? 0) RET ;;
  G "rt_compressed_len" ::= A "mem" (G "rt_dest_len_ptr") ;;
  CALL "arena_reset" [G "rt_arena_base"] ;;
  "mem"⟦G "rt_dest_len_ptr"⟧ ::= BV.cast 64 (G "rt_output_cap") ;;
  "mem"⟦G "rt_source_len_ptr"⟧ ::= BV.cast 64 (G "rt_compressed_len") ;;
  ("rv" ::= CALL "uncompress2" [G "rt_output", G "rt_dest_len_ptr", G "rt_compressed", G "rt_source_len_ptr"] ;;
   G "rt_uncompress_status" ::= V "rv") ;;
  G "rt_output_len" ::= A "mem" (G "rt_dest_len_ptr")

def roundTripProgram : Program where
  ints := ints
  arrays := arrays
  procs := ("main", proc [] ["rv"] roundTripProgramMain) :: procs
  main := "main"

end LHL.Bench.Clib.Zlib
