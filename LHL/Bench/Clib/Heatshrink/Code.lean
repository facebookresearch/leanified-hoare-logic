/-
  SPDX-License-Identifier: ISC

  heatshrink 0.4.1: LZSS compression for embedded systems.

  The transcribed C functions as LHL procedures, and the drivers of the
  library's claim as LHL programs.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  Static configuration (`HEATSHRINK_DYNAMIC_ALLOC` 0): input buffer 32,
  window 8 bits, lookahead 4 bits, `HEATSHRINK_USE_INDEX` 1.  The encoder
  and decoder structures are blocks of `mem` cells in declaration order,
  one cell per scalar or array element (the `int16_t index[512]` is 512
  cells holding 16-bit patterns).  A pointer is a cell offset, cell zero
  is null; C widths are explicit bit-vector operations.  The driver
  (`roundTripProgram`) is the loop of heatshrink's own test
  `compress_and_expand_and_check`: sink, finish, poll until the poll stops
  returning `MORE`, for the encoder then for the decoder.
-/
import LHL.Core
import LHL.Notation
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Heatshrink

def heatshrink_encoder_resetBody : Cmd :=
  "buf_sz" ::= BV.shl 64 2 8 ;;
  CALL "memset" [V "hse" + 523, 0, V "buf_sz"] ;;
  "mem"⟦V "hse" + 0⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hse" + 7⟧ ::= 0 ;;
  "mem"⟦V "hse" + 1⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hse" + 6⟧ ::= BV.lit 8 0 ;;
  "mem"⟦V "hse" + 9⟧ ::= BV.lit 8 128 ;;
  "mem"⟦V "hse" + 8⟧ ::= BV.lit 8 0 ;;
  "mem"⟦V "hse" + 2⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hse" + 4⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hse" + 5⟧ ::= BV.lit 8 0

/-- encoder.c:118-135. -/
def heatshrink_encoder_reset : Proc :=
  proc ["hse"] ["buf_sz"] heatshrink_encoder_resetBody

def heatshrink_encoder_sinkBody : Cmd :=
  WHEN (V "hse" ==? 0 ||? V "in_buf" ==? 0 ||? V "input_size" ==? 0) (
    RETURN (Expr.lit (-1))) ;;
  "fin" ::= CALL "encoder_is_finishing" [V "hse"] ;;
  WHEN (V "fin" !=? 0) (RETURN (Expr.lit (-2))) ;;
  WHEN (A "mem" (V "hse" + 7) !=? 0) (RETURN (Expr.lit (-2))) ;;
  "offset" ::= CALL "encoder_get_input_offset" [V "hse"] ;;
  "write_offset" ::= BV.add 16 (V "offset") (A "mem" (V "hse" + 0)) ;;
  "ibs" ::= CALL "encoder_get_input_buffer_size" [V "hse"] ;;
  "rem" ::= BV.sub 16 (V "ibs") (A "mem" (V "hse" + 0)) ;;
  IF (BV.ult 64 (V "rem") (V "size")) (
    "cp_sz" ::= V "rem") (
    "cp_sz" ::= BV.cast 16 (V "size")) ;;
  CALL "memcpy" [V "hse" + 523 + V "write_offset", V "in_buf", V "cp_sz"] ;;
  "mem"⟦V "input_size"⟧ ::= V "cp_sz" ;;
  "mem"⟦V "hse" + 0⟧ ::= BV.add 16 (A "mem" (V "hse" + 0)) (V "cp_sz") ;;
  WHEN (V "cp_sz" ==? V "rem") ("mem"⟦V "hse" + 7⟧ ::= 1) ;;
  RETURN 0

/-- encoder.c:137-166. -/
def heatshrink_encoder_sink : Proc :=
  proc ["hse", "in_buf", "size", "input_size"] ["fin", "write_offset", "offset", "ibs", "rem", "cp_sz"] heatshrink_encoder_sinkBody

def heatshrink_encoder_pollBody : Cmd :=
  WHEN (V "hse" ==? 0 ||? V "out_buf" ==? 0 ||? V "output_size" ==? 0) (
    RETURN (Expr.lit (-1))) ;;
  WHEN (BV.eq 64 (V "out_buf_size") 0) (RETURN (Expr.lit (-2))) ;;
  "mem"⟦V "output_size"⟧ ::= BV.lit 64 0 ;;
  WHILE BExpr.tt (
    "in_state" ::= A "mem" (V "hse" + 7) ;;
    IF (V "in_state" ==? 0) (
      RETURN 0) (
      IF (V "in_state" ==? 1) (
        CALL "encoder_do_indexing" [V "hse"] ;;
        "mem"⟦V "hse" + 7⟧ ::= 2) (
        IF (V "in_state" ==? 2) (
          "next" ::= CALL "encoder_st_step_search" [V "hse"] ;;
          "mem"⟦V "hse" + 7⟧ ::= BV.cast 8 (V "next")) (
          IF (V "in_state" ==? 3) (
            "next" ::= CALL "encoder_st_yield_tag_bit" [V "hse", V "out_buf", V "out_buf_size", V "output_size"] ;;
            "mem"⟦V "hse" + 7⟧ ::= BV.cast 8 (V "next")) (
            IF (V "in_state" ==? 4) (
              "next" ::= CALL "encoder_st_yield_literal" [V "hse", V "out_buf", V "out_buf_size", V "output_size"] ;;
              "mem"⟦V "hse" + 7⟧ ::= BV.cast 8 (V "next")) (
              IF (V "in_state" ==? 5) (
                "next" ::= CALL "encoder_st_yield_br_index" [V "hse", V "out_buf", V "out_buf_size", V "output_size"] ;;
                "mem"⟦V "hse" + 7⟧ ::= BV.cast 8 (V "next")) (
                IF (V "in_state" ==? 6) (
                  "next" ::= CALL "encoder_st_yield_br_length" [V "hse", V "out_buf", V "out_buf_size", V "output_size"] ;;
                  "mem"⟦V "hse" + 7⟧ ::= BV.cast 8 (V "next")) (
                  IF (V "in_state" ==? 7) (
                    "next" ::= CALL "encoder_st_save_backlog" [V "hse"] ;;
                    "mem"⟦V "hse" + 7⟧ ::= BV.cast 8 (V "next")) (
                    IF (V "in_state" ==? 8) (
                      ("next" ::= CALL "encoder_st_flush_bit_buffer" [V "hse", V "out_buf", V "out_buf_size", V "output_size"] ;;
                       "mem"⟦V "hse" + 7⟧ ::= BV.cast 8 (V "next")) ;;
                      RETURN 0) (
                      IF (V "in_state" ==? 9) (RETURN 0) (RETURN (Expr.lit (-2)))))))))))) ;;
    WHEN (A "mem" (V "hse" + 7) ==? V "in_state") (
      WHEN (BV.eq 64 (A "mem" (V "output_size")) (V "out_buf_size")) (RETURN 1)))

/-- encoder.c:190-250. -/
def heatshrink_encoder_poll : Proc :=
  proc ["hse", "out_buf", "out_buf_size", "output_size"] ["in_state", "next"] heatshrink_encoder_pollBody

def heatshrink_encoder_finishBody : Cmd :=
  WHEN (V "hse" ==? 0) (RETURN (Expr.lit (-1))) ;;
  "mem"⟦V "hse" + 6⟧ ::= BV.bor 8 (A "mem" (V "hse" + 6)) 1 ;;
  WHEN (A "mem" (V "hse" + 7) ==? 0) ("mem"⟦V "hse" + 7⟧ ::= 1) ;;
  IF (A "mem" (V "hse" + 7) ==? 9) (RETURN 0) (RETURN 1)

/-- encoder.c:252-258. -/
def heatshrink_encoder_finish : Proc :=
  proc ["hse"] [] heatshrink_encoder_finishBody

def encoder_st_step_searchBody : Cmd :=
  "window_length" ::= CALL "encoder_get_input_buffer_size" [V "hse"] ;;
  "lookahead_sz" ::= CALL "encoder_get_lookahead_size" [V "hse"] ;;
  "msi" ::= A "mem" (V "hse" + 1) ;;
  "fin" ::= CALL "encoder_is_finishing" [V "hse"] ;;
  IF (V "fin" !=? 0) ("limit" ::= 1) ("limit" ::= V "lookahead_sz") ;;
  WHEN (A "mem" (V "hse" + 0) - V "limit" <? V "msi") (
    IF (V "fin" !=? 0) (RETURN 8) (RETURN 7)) ;;
  "input_offset" ::= CALL "encoder_get_input_offset" [V "hse"] ;;
  "end" ::= BV.add 16 (V "input_offset") (V "msi") ;;
  "start" ::= BV.sub 16 (V "end") (V "window_length") ;;
  "max_possible" ::= V "lookahead_sz" ;;
  WHEN (A "mem" (V "hse" + 0) - V "msi" <? V "lookahead_sz") (
    "max_possible" ::= BV.cast 16 (A "mem" (V "hse" + 0) - V "msi")) ;;
  "mark" ::= G "heap_top" ;;
  "match_length" ::= CALL "arena_alloc" [1] ;;
  WHEN (V "match_length" <? 0) FAIL ;;
  "mem"⟦V "match_length"⟧ ::= BV.lit 16 0 ;;
  "match_pos" ::= CALL "encoder_find_longest_match" [V "hse", V "start", V "end", V "max_possible", V "match_length"] ;;
  IF (V "match_pos" ==? 65535) (
    "mem"⟦V "hse" + 1⟧ ::= BV.add 16 (A "mem" (V "hse" + 1)) 1 ;;
    "mem"⟦V "hse" + 2⟧ ::= BV.lit 16 0 ;;
    G "heap_top" ::= V "mark" ;;
    RETURN 3) (
    "mem"⟦V "hse" + 3⟧ ::= V "match_pos" ;;
    "mem"⟦V "hse" + 2⟧ ::= A "mem" (V "match_length") ;;
    G "heap_top" ::= V "mark" ;;
    RETURN 3)

/-- encoder.c:260-301. -/
def encoder_st_step_search : Proc :=
  proc ["hse"] ["window_length", "lookahead_sz", "msi", "fin", "limit", "input_offset", "end", "start", "max_possible", "mark", "match_length", "match_pos"] encoder_st_step_searchBody

def encoder_st_yield_tag_bitBody : Cmd :=
  "ok" ::= CALL "encoder_can_take_byte" [V "buf", V "buf_size", V "output_size"] ;;
  IF (V "ok" !=? 0) (
    IF (A "mem" (V "hse" + 2) ==? 0) (
      CALL "encoder_add_tag_bit" [V "hse", V "buf", V "buf_size", V "output_size", 1] ;;
      RETURN 4) (
      CALL "encoder_add_tag_bit" [V "hse", V "buf", V "buf_size", V "output_size", 0] ;;
      "mem"⟦V "hse" + 4⟧ ::= BV.sub 16 (A "mem" (V "hse" + 3)) 1 ;;
      "mem"⟦V "hse" + 5⟧ ::= BV.cast 8 8 ;;
      RETURN 5)) (
    RETURN 3)

/-- encoder.c:303-318. -/
def encoder_st_yield_tag_bit : Proc :=
  proc ["hse", "buf", "buf_size", "output_size"] ["ok"] encoder_st_yield_tag_bitBody

def encoder_st_yield_literalBody : Cmd :=
  "ok" ::= CALL "encoder_can_take_byte" [V "buf", V "buf_size", V "output_size"] ;;
  IF (V "ok" !=? 0) (
    CALL "encoder_push_literal_byte" [V "hse", V "buf", V "buf_size", V "output_size"] ;;
    RETURN 2) (
    RETURN 4)

/-- encoder.c:320-328. -/
def encoder_st_yield_literal : Proc :=
  proc ["hse", "buf", "buf_size", "output_size"] ["ok"] encoder_st_yield_literalBody

def encoder_st_yield_br_indexBody : Cmd :=
  "ok" ::= CALL "encoder_can_take_byte" [V "buf", V "buf_size", V "output_size"] ;;
  IF (V "ok" !=? 0) (
    "pushed" ::= CALL "encoder_push_outgoing_bits" [V "hse", V "buf", V "buf_size", V "output_size"] ;;
    IF (V "pushed" >? 0) (
      RETURN 5) (
      "mem"⟦V "hse" + 4⟧ ::= BV.sub 16 (A "mem" (V "hse" + 2)) 1 ;;
      "mem"⟦V "hse" + 5⟧ ::= BV.cast 8 4 ;;
      RETURN 6)) (
    RETURN 5)

/-- encoder.c:330-344. -/
def encoder_st_yield_br_index : Proc :=
  proc ["hse", "buf", "buf_size", "output_size"] ["ok", "pushed"] encoder_st_yield_br_indexBody

def encoder_st_yield_br_lengthBody : Cmd :=
  "ok" ::= CALL "encoder_can_take_byte" [V "buf", V "buf_size", V "output_size"] ;;
  IF (V "ok" !=? 0) (
    "pushed" ::= CALL "encoder_push_outgoing_bits" [V "hse", V "buf", V "buf_size", V "output_size"] ;;
    IF (V "pushed" >? 0) (
      RETURN 6) (
      "mem"⟦V "hse" + 1⟧ ::= BV.add 16 (A "mem" (V "hse" + 1)) (A "mem" (V "hse" + 2)) ;;
      "mem"⟦V "hse" + 2⟧ ::= BV.lit 16 0 ;;
      RETURN 2)) (
    RETURN 6)

/-- encoder.c:346-360. -/
def encoder_st_yield_br_length : Proc :=
  proc ["hse", "buf", "buf_size", "output_size"] ["ok", "pushed"] encoder_st_yield_br_lengthBody

def encoder_st_save_backlogBody : Cmd :=
  CALL "encoder_save_backlog" [V "hse"] ;;
  RETURN 0

/-- encoder.c:362-366. -/
def encoder_st_save_backlog : Proc :=
  proc ["hse"] [] encoder_st_save_backlogBody

def encoder_st_flush_bit_bufferBody : Cmd :=
  IF (A "mem" (V "hse" + 9) ==? 128) (
    RETURN 9) (
    "ok" ::= CALL "encoder_can_take_byte" [V "buf", V "buf_size", V "output_size"] ;;
    IF (V "ok" !=? 0) (
      ("at" ::= A "mem" (V "output_size") ;;
       "mem"⟦V "output_size"⟧ ::= BV.add 64 (V "at") 1 ;;
       "mem"⟦V "buf" + V "at"⟧ ::= BV.cast 8 (A "mem" (V "hse" + 8))) ;;
      RETURN 9) (
      RETURN 8))

/-- encoder.c:368-381. -/
def encoder_st_flush_bit_buffer : Proc :=
  proc ["hse", "buf", "buf_size", "output_size"] ["ok", "at"] encoder_st_flush_bit_bufferBody

def encoder_add_tag_bitBody : Cmd :=
  CALL "encoder_push_bits" [V "hse", 1, V "tag", V "buf", V "buf_size", V "output_size"]

/-- encoder.c:383-386. -/
def encoder_add_tag_bit : Proc :=
  proc ["hse", "buf", "buf_size", "output_size", "tag"] [] encoder_add_tag_bitBody

def encoder_get_input_offsetBody : Cmd :=
  "size" ::= CALL "encoder_get_input_buffer_size" [V "hse"] ;;
  RETURN (V "size")

/-- encoder.c:388-390. -/
def encoder_get_input_offset : Proc :=
  proc ["hse"] ["size"] encoder_get_input_offsetBody

def encoder_get_input_buffer_sizeBody : Cmd :=
  RETURN (BV.cast 16 (BV.shl 32 1 8))

/-- encoder.c:392-395. -/
def encoder_get_input_buffer_size : Proc :=
  proc ["hse"] [] encoder_get_input_buffer_sizeBody

def encoder_get_lookahead_sizeBody : Cmd :=
  RETURN (BV.cast 16 (BV.shl 32 1 4))

/-- encoder.c:397-400. -/
def encoder_get_lookahead_size : Proc :=
  proc ["hse"] [] encoder_get_lookahead_sizeBody

def encoder_do_indexingBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "last" ::= CALL "arena_alloc" [256] ;;
  WHEN (V "last" <? 0) FAIL ;;
  "j" ::= 0 ;;
  WHILE (V "j" <? 256) (
    "mem"⟦V "last" + V "j"⟧ ::= BV.lit 16 65535 ;;
    "j" ::= V "j" + 1) ;;
  "input_offset" ::= CALL "encoder_get_input_offset" [V "hse"] ;;
  "end" ::= BV.add 16 (V "input_offset") (A "mem" (V "hse" + 0)) ;;
  "i" ::= BV.lit 16 0 ;;
  WHILE (V "i" <? V "end") (
    "v" ::= BV.cast 8 (A "mem" (V "hse" + 523 + V "i")) ;;
    "lv" ::= A "mem" (V "last" + V "v") ;;
    "mem"⟦V "hse" + 11 + V "i"⟧ ::= BV.cast 16 (V "lv") ;;
    "mem"⟦V "last" + V "v"⟧ ::= BV.cast 16 (V "i") ;;
    "i" ::= BV.add 16 (V "i") 1) ;;
  G "heap_top" ::= V "mark"

/-- encoder.c:402-439. -/
def encoder_do_indexing : Proc :=
  proc ["hse"] ["mark", "last", "j", "input_offset", "end", "i", "v", "lv"] encoder_do_indexingBody

def encoder_is_finishingBody : Cmd :=
  RETURN (BV.band 8 (A "mem" (V "hse" + 6)) 1)

/-- encoder.c:441-443. -/
def encoder_is_finishing : Proc :=
  proc ["hse"] [] encoder_is_finishingBody

def encoder_can_take_byteBody : Cmd :=
  IF (BV.ult 64 (A "mem" (V "output_size")) (V "buf_size")) (RETURN 1) (RETURN 0)

/-- encoder.c:445-447. -/
def encoder_can_take_byte : Proc :=
  proc ["buf", "buf_size", "output_size"] [] encoder_can_take_byteBody

def encoder_find_longest_matchBody : Cmd :=
  "buf" ::= V "hse" + 523 ;;
  "match_maxlen" ::= BV.lit 16 0 ;;
  "match_index" ::= 65535 ;;
  "len" ::= BV.lit 16 0 ;;
  "needlepoint" ::= V "buf" + V "end" ;;
  "pos" ::= BV.cast 16 (A "mem" (V "hse" + 11 + V "end")) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? BV.sle 16 (V "start") (V "pos")) (
    "pospoint" ::= V "buf" + V "pos" ;;
    "len" ::= BV.lit 16 0 ;;
    IF (BV.cast 8 (A "mem" (V "pospoint" + V "match_maxlen")) !=? BV.cast 8 (A "mem" (V "needlepoint" + V "match_maxlen"))) (
      "pos" ::= BV.cast 16 (A "mem" (V "hse" + 11 + V "pos"))) (
      "len" ::= BV.lit 16 1 ;;
      "go2" ::= 1 ;;
      WHILE (V "go2" ==? 1 &&? V "len" <? V "maxlen") (
        IF (BV.cast 8 (A "mem" (V "pospoint" + V "len")) !=? BV.cast 8 (A "mem" (V "needlepoint" + V "len"))) (
          "go2" ::= 0) (
          "len" ::= BV.add 16 (V "len") 1)) ;;
      IF (V "match_maxlen" <? V "len") (
        "match_maxlen" ::= V "len" ;;
        "match_index" ::= BV.cast 16 (V "pos") ;;
        IF (V "len" ==? V "maxlen") (
          "go" ::= 0) (
          "pos" ::= BV.cast 16 (A "mem" (V "hse" + 11 + V "pos")))) (
        "pos" ::= BV.cast 16 (A "mem" (V "hse" + 11 + V "pos"))))) ;;
  "break_even_point" ::= 1 + 8 + 4 ;;
  WHEN (BV.udiv 64 (V "break_even_point") 8 <? V "match_maxlen") (
    "mem"⟦V "match_length"⟧ ::= V "match_maxlen" ;;
    RETURN (BV.sub 16 (V "end") (V "match_index"))) ;;
  RETURN 65535

/-- encoder.c:451-526, the index branch. -/
def encoder_find_longest_match : Proc :=
  proc ["hse", "start", "end", "maxlen", "match_length"] ["buf", "match_maxlen", "match_index", "len", "needlepoint", "pos", "pospoint", "go", "go2", "break_even_point"] encoder_find_longest_matchBody

def encoder_push_outgoing_bitsBody : Cmd :=
  "count" ::= BV.lit 8 0 ;;
  "bits" ::= BV.lit 8 0 ;;
  IF (A "mem" (V "hse" + 5) >? 8) (
    "count" ::= BV.lit 8 8 ;;
    "bits" ::= BV.cast 8 (BV.lshr 32 (A "mem" (V "hse" + 4)) (A "mem" (V "hse" + 5) - 8))) (
    "count" ::= A "mem" (V "hse" + 5) ;;
    "bits" ::= BV.cast 8 (A "mem" (V "hse" + 4))) ;;
  WHEN (V "count" >? 0) (
    CALL "encoder_push_bits" [V "hse", V "count", V "bits", V "buf", V "buf_size", V "output_size"] ;;
    "mem"⟦V "hse" + 5⟧ ::= BV.sub 8 (A "mem" (V "hse" + 5)) (V "count")) ;;
  RETURN (V "count")

/-- encoder.c:528-545. -/
def encoder_push_outgoing_bits : Proc :=
  proc ["hse", "buf", "buf_size", "output_size"] ["count", "bits"] encoder_push_outgoing_bitsBody

def encoder_push_bitsBody : Cmd :=
  IF (V "count" ==? 8 &&? A "mem" (V "hse" + 9) ==? 128) (
    "at" ::= A "mem" (V "output_size") ;;
    "mem"⟦V "output_size"⟧ ::= BV.add 64 (V "at") 1 ;;
    "mem"⟦V "buf" + V "at"⟧ ::= BV.cast 8 (V "bits")) (
    "i" ::= V "count" - 1 ;;
    WHILE (V "i" >=? 0) (
      WHEN (BV.band 32 (V "bits") (BV.shl 32 1 (V "i")) !=? 0) (
        "mem"⟦V "hse" + 8⟧ ::= BV.bor 8 (A "mem" (V "hse" + 8)) (A "mem" (V "hse" + 9))) ;;
      "mem"⟦V "hse" + 9⟧ ::= BV.lshr 8 (A "mem" (V "hse" + 9)) 1 ;;
      WHEN (A "mem" (V "hse" + 9) ==? 0) (
        "mem"⟦V "hse" + 9⟧ ::= BV.lit 8 128 ;;
        ("at" ::= A "mem" (V "output_size") ;;
         "mem"⟦V "output_size"⟧ ::= BV.add 64 (V "at") 1 ;;
         "mem"⟦V "buf" + V "at"⟧ ::= BV.cast 8 (A "mem" (V "hse" + 8))) ;;
        "mem"⟦V "hse" + 8⟧ ::= BV.lit 8 0) ;;
      "i" ::= V "i" - 1))

/-- encoder.c:549-575. -/
def encoder_push_bits : Proc :=
  proc ["hse", "count", "bits", "buf", "buf_size", "output_size"] ["i", "at"] encoder_push_bitsBody

def encoder_push_literal_byteBody : Cmd :=
  "processed_offset" ::= BV.sub 16 (A "mem" (V "hse" + 1)) 1 ;;
  "input_offset" ::= CALL "encoder_get_input_offset" [V "hse"] ;;
  "input_offset" ::= BV.add 16 (V "input_offset") (V "processed_offset") ;;
  "c" ::= BV.cast 8 (A "mem" (V "hse" + 523 + V "input_offset")) ;;
  CALL "encoder_push_bits" [V "hse", 8, V "c", V "buf", V "buf_size", V "output_size"]

/-- encoder.c:577-584. -/
def encoder_push_literal_byte : Proc :=
  proc ["hse", "buf", "buf_size", "output_size"] ["processed_offset", "input_offset", "c"] encoder_push_literal_byteBody

def encoder_save_backlogBody : Cmd :=
  "input_buf_sz" ::= CALL "encoder_get_input_buffer_size" [V "hse"] ;;
  "msi" ::= A "mem" (V "hse" + 1) ;;
  "rem" ::= BV.sub 16 (V "input_buf_sz") (V "msi") ;;
  "shift_sz" ::= BV.add 16 (V "input_buf_sz") (V "rem") ;;
  CALL "memmove" [V "hse" + 523, V "hse" + 523 + BV.sub 64 (V "input_buf_sz") (V "rem"), V "shift_sz"] ;;
  "mem"⟦V "hse" + 1⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hse" + 0⟧ ::= BV.sub 16 (A "mem" (V "hse" + 0)) (BV.sub 64 (V "input_buf_sz") (V "rem"))

/-- encoder.c:586-604. -/
def encoder_save_backlog : Proc :=
  proc ["hse"] ["input_buf_sz", "msi", "rem", "shift_sz"] encoder_save_backlogBody

def heatshrink_decoder_resetBody : Cmd :=
  "buf_sz" ::= BV.shl 64 1 8 ;;
  "input_sz" ::= 32 ;;
  CALL "memset" [V "hsd" + 8, 0, BV.add 64 (V "buf_sz") (V "input_sz")] ;;
  "mem"⟦V "hsd" + 5⟧ ::= 0 ;;
  "mem"⟦V "hsd" + 0⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hsd" + 1⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hsd" + 7⟧ ::= BV.lit 8 0 ;;
  "mem"⟦V "hsd" + 6⟧ ::= BV.lit 8 0 ;;
  "mem"⟦V "hsd" + 2⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hsd" + 3⟧ ::= BV.lit 16 0 ;;
  "mem"⟦V "hsd" + 4⟧ ::= BV.lit 16 0

/-- decoder.c:80-92. -/
def heatshrink_decoder_reset : Proc :=
  proc ["hsd"] ["buf_sz", "input_sz"] heatshrink_decoder_resetBody

def heatshrink_decoder_sinkBody : Cmd :=
  WHEN (V "hsd" ==? 0 ||? V "in_buf" ==? 0 ||? V "input_size" ==? 0) (
    RETURN (Expr.lit (-1))) ;;
  "rem" ::= BV.sub 64 32 (A "mem" (V "hsd" + 0)) ;;
  WHEN (BV.eq 64 (V "rem") 0) (
    "mem"⟦V "input_size"⟧ ::= BV.lit 64 0 ;;
    RETURN 1) ;;
  WHEN (BV.ult 64 (V "rem") (V "size")) ("size" ::= V "rem") ;;
  CALL "memcpy" [V "hsd" + 8 + A "mem" (V "hsd" + 0), V "in_buf", V "size"] ;;
  "mem"⟦V "hsd" + 0⟧ ::= BV.add 16 (A "mem" (V "hsd" + 0)) (V "size") ;;
  "mem"⟦V "input_size"⟧ ::= V "size" ;;
  RETURN 0

/-- decoder.c:95-114. -/
def heatshrink_decoder_sink : Proc :=
  proc ["hsd", "in_buf", "size", "input_size"] ["rem"] heatshrink_decoder_sinkBody

def heatshrink_decoder_pollBody : Cmd :=
  WHEN (V "hsd" ==? 0 ||? V "out_buf" ==? 0 ||? V "output_size" ==? 0) (
    RETURN (Expr.lit (-1))) ;;
  "mem"⟦V "output_size"⟧ ::= BV.lit 64 0 ;;
  WHILE BExpr.tt (
    "in_state" ::= A "mem" (V "hsd" + 5) ;;
    IF (V "in_state" ==? 0) (
      "next" ::= CALL "decoder_st_tag_bit" [V "hsd"]) (
      IF (V "in_state" ==? 1) (
        "next" ::= CALL "decoder_st_yield_literal" [V "hsd", V "out_buf", V "out_buf_size", V "output_size"]) (
        IF (V "in_state" ==? 2) (
          "next" ::= CALL "decoder_st_backref_index_msb" [V "hsd"]) (
          IF (V "in_state" ==? 3) (
            "next" ::= CALL "decoder_st_backref_index_lsb" [V "hsd"]) (
            IF (V "in_state" ==? 4) (
              "next" ::= CALL "decoder_st_backref_count_msb" [V "hsd"]) (
              IF (V "in_state" ==? 5) (
                "next" ::= CALL "decoder_st_backref_count_lsb" [V "hsd"]) (
                IF (V "in_state" ==? 6) (
                  "next" ::= CALL "decoder_st_yield_backref" [V "hsd", V "out_buf", V "out_buf_size", V "output_size"]) (
                  RETURN (Expr.lit (-2))))))))) ;;
    "mem"⟦V "hsd" + 5⟧ ::= BV.cast 8 (V "next") ;;
    WHEN (A "mem" (V "hsd" + 5) ==? V "in_state") (
      WHEN (BV.eq 64 (A "mem" (V "output_size")) (V "out_buf_size")) (RETURN 1) ;;
      RETURN 0))

/-- decoder.c:135-184. -/
def heatshrink_decoder_poll : Proc :=
  proc ["hsd", "out_buf", "out_buf_size", "output_size"] ["in_state", "next"] heatshrink_decoder_pollBody

def heatshrink_decoder_finishBody : Cmd :=
  WHEN (V "hsd" ==? 0) (RETURN (Expr.lit (-1))) ;;
  "st" ::= A "mem" (V "hsd" + 5) ;;
  IF (V "st" ==? 0 ||? V "st" ==? 3 ||? V "st" ==? 2 ||? V "st" ==? 5 ||? V "st" ==? 4 ||? V "st" ==? 1) (
    IF (A "mem" (V "hsd" + 0) ==? 0) (RETURN 0) (RETURN 1)) (
    RETURN 1)

/-- decoder.c:337-361. -/
def heatshrink_decoder_finish : Proc :=
  proc ["hsd"] ["st"] heatshrink_decoder_finishBody

def decoder_get_bitsBody : Cmd :=
  "accumulator" ::= BV.lit 16 0 ;;
  "i" ::= 0 ;;
  WHEN (V "count" >? 15) (RETURN 65535) ;;
  WHEN (A "mem" (V "hsd" + 0) ==? 0) (
    WHEN (A "mem" (V "hsd" + 7) <? BV.shl 32 1 (V "count" - 1)) (RETURN 65535)) ;;
  WHILE (V "i" <? V "count") (
    WHEN (A "mem" (V "hsd" + 7) ==? 0) (
      WHEN (A "mem" (V "hsd" + 0) ==? 0) (RETURN 65535) ;;
      "mem"⟦V "hsd" + 6⟧ ::= BV.cast 8 (A "mem" (V "hsd" + 8 + A "mem" (V "hsd" + 1))) ;;
      "mem"⟦V "hsd" + 1⟧ ::= BV.add 16 (A "mem" (V "hsd" + 1)) 1 ;;
      WHEN (A "mem" (V "hsd" + 1) ==? A "mem" (V "hsd" + 0)) (
        "mem"⟦V "hsd" + 1⟧ ::= BV.lit 16 0 ;;
        "mem"⟦V "hsd" + 0⟧ ::= BV.lit 16 0) ;;
      "mem"⟦V "hsd" + 7⟧ ::= BV.lit 8 128) ;;
    "accumulator" ::= BV.shl 16 (V "accumulator") 1 ;;
    WHEN (BV.band 8 (A "mem" (V "hsd" + 6)) (A "mem" (V "hsd" + 7)) !=? 0) (
      "accumulator" ::= BV.bor 16 (V "accumulator") 1) ;;
    "mem"⟦V "hsd" + 7⟧ ::= BV.lshr 8 (A "mem" (V "hsd" + 7)) 1 ;;
    "i" ::= V "i" + 1) ;;
  RETURN (V "accumulator")

/-- decoder.c:290-335. Returns `NO_BITS` on end of input or for more than 15 bits. -/
def decoder_get_bits : Proc :=
  proc ["hsd", "count"] ["accumulator", "i"] decoder_get_bitsBody

def decoder_push_byteBody : Cmd :=
  "at" ::= A "mem" (V "output_size") ;;
  "mem"⟦V "output_size"⟧ ::= BV.add 64 (V "at") 1 ;;
  "mem"⟦V "buf" + V "at"⟧ ::= BV.cast 8 (V "byte")

/-- decoder.c:363-367. `oi->buf[(*oi->output_size)++] = byte`. -/
def decoder_push_byte : Proc :=
  proc ["hsd", "buf", "buf_size", "output_size", "byte"] ["at"] decoder_push_byteBody

def decoder_st_tag_bitBody : Cmd :=
  "bits" ::= CALL "decoder_get_bits" [V "hsd", 1] ;;
  IF (V "bits" ==? 65535) (
    RETURN 0) (
    IF (V "bits" !=? 0) (
      RETURN 1) (
      IF (8 <? 8) (
        RETURN 2) (
        "mem"⟦V "hsd" + 3⟧ ::= BV.lit 16 0 ;;
        RETURN 3)))

/-- decoder.c:186-198. -/
def decoder_st_tag_bit : Proc :=
  proc ["hsd"] ["bits"] decoder_st_tag_bitBody

def decoder_st_yield_literalBody : Cmd :=
  IF (BV.ult 64 (A "mem" (V "output_size")) (V "buf_size")) (
    "byte" ::= CALL "decoder_get_bits" [V "hsd", 8] ;;
    WHEN (V "byte" ==? 65535) (RETURN 1) ;;
    "mask" ::= BV.cast 16 (BV.shl 32 1 8 - 1) ;;
    "c" ::= BV.cast 8 (BV.band 16 (V "byte") 255) ;;
    "at" ::= BV.band 32 (A "mem" (V "hsd" + 4)) (V "mask") ;;
    "mem"⟦V "hsd" + 4⟧ ::= BV.add 16 (A "mem" (V "hsd" + 4)) 1 ;;
    "mem"⟦V "hsd" + 40 + V "at"⟧ ::= V "c" ;;
    CALL "decoder_push_byte" [V "hsd", V "buf", V "buf_size", V "output_size", V "c"] ;;
    RETURN 0) (
    RETURN 1)

/-- decoder.c:200-218. -/
def decoder_st_yield_literal : Proc :=
  proc ["hsd", "buf", "buf_size", "output_size"] ["byte", "mask", "c", "at"] decoder_st_yield_literalBody

def decoder_st_backref_index_msbBody : Cmd :=
  "bit_ct" ::= 8 ;;
  "bits" ::= CALL "decoder_get_bits" [V "hsd", BV.cast 8 (V "bit_ct" - 8)] ;;
  WHEN (V "bits" ==? 65535) (RETURN 2) ;;
  "mem"⟦V "hsd" + 3⟧ ::= BV.cast 16 (BV.shl 32 (V "bits") 8) ;;
  RETURN 3

/-- decoder.c:220-228; unreachable with an 8-bit window. -/
def decoder_st_backref_index_msb : Proc :=
  proc ["hsd"] ["bit_ct", "bits"] decoder_st_backref_index_msbBody

def decoder_st_backref_index_lsbBody : Cmd :=
  "bit_ct" ::= 8 ;;
  IF (V "bit_ct" <? 8) (
    "bits" ::= CALL "decoder_get_bits" [V "hsd", V "bit_ct"]) (
    "bits" ::= CALL "decoder_get_bits" [V "hsd", 8]) ;;
  WHEN (V "bits" ==? 65535) (RETURN 3) ;;
  "mem"⟦V "hsd" + 3⟧ ::= BV.bor 16 (A "mem" (V "hsd" + 3)) (V "bits") ;;
  "mem"⟦V "hsd" + 3⟧ ::= BV.add 16 (A "mem" (V "hsd" + 3)) 1 ;;
  "br_bit_ct" ::= 4 ;;
  "mem"⟦V "hsd" + 2⟧ ::= BV.lit 16 0 ;;
  IF (V "br_bit_ct" >? 8) (RETURN 4) (RETURN 5)

/-- decoder.c:230-240. -/
def decoder_st_backref_index_lsb : Proc :=
  proc ["hsd"] ["bit_ct", "bits", "br_bit_ct"] decoder_st_backref_index_lsbBody

def decoder_st_backref_count_msbBody : Cmd :=
  "br_bit_ct" ::= 4 ;;
  "bits" ::= CALL "decoder_get_bits" [V "hsd", BV.cast 8 (V "br_bit_ct" - 8)] ;;
  WHEN (V "bits" ==? 65535) (RETURN 4) ;;
  "mem"⟦V "hsd" + 2⟧ ::= BV.cast 16 (BV.shl 32 (V "bits") 8) ;;
  RETURN 5

/-- decoder.c:242-250; unreachable with a 4-bit lookahead. -/
def decoder_st_backref_count_msb : Proc :=
  proc ["hsd"] ["br_bit_ct", "bits"] decoder_st_backref_count_msbBody

def decoder_st_backref_count_lsbBody : Cmd :=
  "br_bit_ct" ::= 4 ;;
  IF (V "br_bit_ct" <? 8) (
    "bits" ::= CALL "decoder_get_bits" [V "hsd", V "br_bit_ct"]) (
    "bits" ::= CALL "decoder_get_bits" [V "hsd", 8]) ;;
  WHEN (V "bits" ==? 65535) (RETURN 5) ;;
  "mem"⟦V "hsd" + 2⟧ ::= BV.bor 16 (A "mem" (V "hsd" + 2)) (V "bits") ;;
  "mem"⟦V "hsd" + 2⟧ ::= BV.add 16 (A "mem" (V "hsd" + 2)) 1 ;;
  RETURN 6

/-- decoder.c:252-260. -/
def decoder_st_backref_count_lsb : Proc :=
  proc ["hsd"] ["br_bit_ct", "bits"] decoder_st_backref_count_lsbBody

def decoder_st_yield_backrefBody : Cmd :=
  "count" ::= BV.sub 64 (V "buf_size") (A "mem" (V "output_size")) ;;
  WHEN (BV.ult 64 0 (V "count")) (
    "i" ::= BV.lit 64 0 ;;
    WHEN (BV.ult 64 (A "mem" (V "hsd" + 2)) (V "count")) ("count" ::= A "mem" (V "hsd" + 2)) ;;
    "mask" ::= BV.cast 16 (BV.shl 32 1 8 - 1) ;;
    "neg_offset" ::= A "mem" (V "hsd" + 3) ;;
    WHILE (BV.ult 64 (V "i") (V "count")) (
      "c" ::= BV.cast 8 (A "mem" (V "hsd" + 40 + BV.band 32 (BV.sub 32 (A "mem" (V "hsd" + 4)) (V "neg_offset")) (V "mask"))) ;;
      CALL "decoder_push_byte" [V "hsd", V "buf", V "buf_size", V "output_size", V "c"] ;;
      "mem"⟦V "hsd" + 40 + BV.band 32 (A "mem" (V "hsd" + 4)) (V "mask")⟧ ::= V "c" ;;
      "mem"⟦V "hsd" + 4⟧ ::= BV.add 16 (A "mem" (V "hsd" + 4)) 1 ;;
      "i" ::= BV.add 64 (V "i") 1) ;;
    "mem"⟦V "hsd" + 2⟧ ::= BV.sub 16 (A "mem" (V "hsd" + 2)) (V "count") ;;
    WHEN (A "mem" (V "hsd" + 2) ==? 0) (RETURN 0)) ;;
  RETURN 6

/-- decoder.c:262-286. -/
def decoder_st_yield_backref : Proc :=
  proc ["hsd", "buf", "buf_size", "output_size"] ["count", "i", "mask", "neg_offset", "c"] decoder_st_yield_backrefBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  (("heatshrink_encoder_reset" : PName), heatshrink_encoder_reset),
  (("heatshrink_encoder_sink" : PName), heatshrink_encoder_sink),
  (("heatshrink_encoder_poll" : PName), heatshrink_encoder_poll),
  (("heatshrink_encoder_finish" : PName), heatshrink_encoder_finish),
  (("encoder_st_step_search" : PName), encoder_st_step_search),
  (("encoder_st_yield_tag_bit" : PName), encoder_st_yield_tag_bit),
  (("encoder_st_yield_literal" : PName), encoder_st_yield_literal),
  (("encoder_st_yield_br_index" : PName), encoder_st_yield_br_index),
  (("encoder_st_yield_br_length" : PName), encoder_st_yield_br_length),
  (("encoder_st_save_backlog" : PName), encoder_st_save_backlog),
  (("encoder_st_flush_bit_buffer" : PName), encoder_st_flush_bit_buffer),
  (("encoder_add_tag_bit" : PName), encoder_add_tag_bit),
  (("encoder_get_input_offset" : PName), encoder_get_input_offset),
  (("encoder_get_input_buffer_size" : PName), encoder_get_input_buffer_size),
  (("encoder_get_lookahead_size" : PName), encoder_get_lookahead_size),
  (("encoder_do_indexing" : PName), encoder_do_indexing),
  (("encoder_is_finishing" : PName), encoder_is_finishing),
  (("encoder_can_take_byte" : PName), encoder_can_take_byte),
  (("encoder_find_longest_match" : PName), encoder_find_longest_match),
  (("encoder_push_outgoing_bits" : PName), encoder_push_outgoing_bits),
  (("encoder_push_bits" : PName), encoder_push_bits),
  (("encoder_push_literal_byte" : PName), encoder_push_literal_byte),
  (("encoder_save_backlog" : PName), encoder_save_backlog),
  (("arena_reset" : PName), Memory.arena_reset),
  (("arena_alloc" : PName), Memory.arena_alloc),
  (("memset" : PName), Memory.memset),
  (("memcpy" : PName), Memory.memcpy),
  (("memmove" : PName), Memory.memmove),
  (("heatshrink_decoder_reset" : PName), heatshrink_decoder_reset),
  (("heatshrink_decoder_sink" : PName), heatshrink_decoder_sink),
  (("heatshrink_decoder_poll" : PName), heatshrink_decoder_poll),
  (("heatshrink_decoder_finish" : PName), heatshrink_decoder_finish),
  (("decoder_get_bits" : PName), decoder_get_bits),
  (("decoder_push_byte" : PName), decoder_push_byte),
  (("decoder_st_tag_bit" : PName), decoder_st_tag_bit),
  (("decoder_st_yield_literal" : PName), decoder_st_yield_literal),
  (("decoder_st_backref_index_msb" : PName), decoder_st_backref_index_msb),
  (("decoder_st_backref_index_lsb" : PName), decoder_st_backref_index_lsb),
  (("decoder_st_backref_count_msb" : PName), decoder_st_backref_count_msb),
  (("decoder_st_backref_count_lsb" : PName), decoder_st_backref_count_lsb),
  (("decoder_st_yield_backref" : PName), decoder_st_yield_backref)]

/-- The global scalars. -/
def ints : List GVar := [("mem_cap" : GVar), ("heap_top" : GVar), ("rt_arena_base" : GVar), ("rt_hse" : GVar), ("rt_hsd" : GVar), ("rt_source" : GVar), ("rt_source_len" : GVar), ("rt_compressed" : GVar), ("rt_compressed_cap" : GVar), ("rt_output" : GVar), ("rt_output_cap" : GVar), ("rt_count_ptr" : GVar), ("rt_ok" : GVar), ("rt_sunk" : GVar), ("rt_polled" : GVar), ("rt_res" : GVar), ("rt_compressed_len" : GVar), ("rt_output_len" : GVar)]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

def roundTripProgramMain : Cmd :=
  CALL "arena_reset" [G "rt_arena_base"] ;;
  G "rt_ok" ::= 1 ;;
  (CALL "heatshrink_encoder_reset" [G "rt_hse"] ;;
   G "rt_sunk" ::= BV.lit 64 0 ;;
   G "rt_polled" ::= BV.lit 64 0 ;;
   WHILE (BV.ult 64 (G "rt_sunk") (G "rt_source_len") &&? G "rt_ok" ==? 1) (
     ("rv" ::= CALL "heatshrink_encoder_sink" [G "rt_hse", G "rt_source" + G "rt_sunk", BV.sub 64 (G "rt_source_len") (G "rt_sunk"), G "rt_count_ptr"] ;;
      G "rt_res" ::= V "rv") ;;
     IF (G "rt_res" <? 0) (
       G "rt_ok" ::= 0) (
       G "rt_sunk" ::= BV.add 64 (G "rt_sunk") (A "mem" (G "rt_count_ptr")) ;;
       WHEN (BV.eq 64 (G "rt_sunk") (G "rt_source_len")) (
         "rv" ::= CALL "heatshrink_encoder_finish" [G "rt_hse"] ;;
         G "rt_res" ::= V "rv") ;;
       G "rt_res" ::= 1 ;;
       WHILE (G "rt_res" ==? 1) (
         ("rv" ::= CALL "heatshrink_encoder_poll" [G "rt_hse", G "rt_compressed" + G "rt_polled", BV.sub 64 (G "rt_compressed_cap") (G "rt_polled"), G "rt_count_ptr"] ;;
          G "rt_res" ::= V "rv") ;;
         G "rt_polled" ::= BV.add 64 (G "rt_polled") (A "mem" (G "rt_count_ptr"))) ;;
       WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0) ;;
       WHEN (BV.eq 64 (G "rt_sunk") (G "rt_source_len")) (
         ("rv" ::= CALL "heatshrink_encoder_finish" [G "rt_hse"] ;;
          G "rt_res" ::= V "rv") ;;
         WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0)))) ;;
   G "rt_compressed_len" ::= G "rt_polled") ;;
  CALL "heatshrink_decoder_reset" [G "rt_hsd"] ;;
  G "rt_sunk" ::= BV.lit 64 0 ;;
  G "rt_polled" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (G "rt_sunk") (G "rt_compressed_len") &&? G "rt_ok" ==? 1) (
    ("rv" ::= CALL "heatshrink_decoder_sink" [G "rt_hsd", G "rt_compressed" + G "rt_sunk", BV.sub 64 (G "rt_compressed_len") (G "rt_sunk"), G "rt_count_ptr"] ;;
     G "rt_res" ::= V "rv") ;;
    IF (G "rt_res" <? 0) (
      G "rt_ok" ::= 0) (
      G "rt_sunk" ::= BV.add 64 (G "rt_sunk") (A "mem" (G "rt_count_ptr")) ;;
      G "rt_res" ::= 1 ;;
      WHILE (G "rt_res" ==? 1) (
        ("rv" ::= CALL "heatshrink_decoder_poll" [G "rt_hsd", G "rt_output" + G "rt_polled", BV.sub 64 (G "rt_output_cap") (G "rt_polled"), G "rt_count_ptr"] ;;
         G "rt_res" ::= V "rv") ;;
        G "rt_polled" ::= BV.add 64 (G "rt_polled") (A "mem" (G "rt_count_ptr"))) ;;
      WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0))) ;;
  ("rv" ::= CALL "heatshrink_decoder_finish" [G "rt_hsd"] ;;
   G "rt_res" ::= V "rv") ;;
  WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0) ;;
  G "rt_output_len" ::= G "rt_polled"

def roundTripProgram : Program where
  ints := ints
  arrays := arrays
  procs := ("main", proc [] ["rv"] roundTripProgramMain) :: procs
  main := "main"

end LHL.Bench.Clib.Heatshrink
