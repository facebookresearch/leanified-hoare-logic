-- SPDX-License-Identifier: Apache-2.0
/-
  Contracts of the heatshrink procedures, as a table: a proof may use it or not.

  Generated from the clib task statements (do not edit).
  Each procedure's contract is the one its own clib task states (or, without
  a task of its own, the one its callers assume).  `specContracts F
  contractTable` is a contract table (`LHL/Logic/Tables.lean`).
-/
import LHL.Bench.Clib.Heatshrink.Contracts

namespace LHL.Bench.Clib.Heatshrink.Specs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

/-- The contracts of the library's procedures, by procedure name. -/
def contractTable : List (PName × Contract) :=
  [
    (("arena_alloc" : PName), ArenaAlloc.contract),
    (("arena_reset" : PName), ArenaReset.contract),
    (("heatshrink_decoder_finish" : PName), DecoderFinish.contract),
    (("decoder_get_bits" : PName), DecoderGetBits.contract),
    (("heatshrink_decoder_poll" : PName), DecoderPoll.contract),
    (("decoder_push_byte" : PName), DecoderPushByte.contract),
    (("heatshrink_decoder_reset" : PName), DecoderReset.contract),
    (("heatshrink_decoder_sink" : PName), DecoderSink.contract),
    (("decoder_st_backref_count_lsb" : PName), DecoderStBackrefCountLsb.contract),
    (("decoder_st_backref_index_lsb" : PName), DecoderStBackrefIndexLsb.contract),
    (("decoder_st_tag_bit" : PName), DecoderStTagBit.contract),
    (("decoder_st_yield_backref" : PName), DecoderStYieldBackref.contract),
    (("decoder_st_yield_literal" : PName), DecoderStYieldLiteral.contract),
    (("encoder_add_tag_bit" : PName), EncoderAddTagBit.contract),
    (("encoder_can_take_byte" : PName), EncoderCanTakeByte.contract),
    (("encoder_do_indexing" : PName), EncoderDoIndexing.contract),
    (("encoder_find_longest_match" : PName), EncoderFindLongestMatch.contract),
    (("heatshrink_encoder_finish" : PName), EncoderFinish.contract),
    (("encoder_get_input_buffer_size" : PName), EncoderGetInputBufferSize.contract),
    (("encoder_get_input_offset" : PName), EncoderGetInputOffset.contract),
    (("encoder_get_lookahead_size" : PName), EncoderGetLookaheadSize.contract),
    (("encoder_is_finishing" : PName), EncoderIsFinishing.contract),
    (("heatshrink_encoder_poll" : PName), EncoderPoll.contract),
    (("encoder_push_bits" : PName), EncoderPushBits.contract),
    (("encoder_push_literal_byte" : PName), EncoderPushLiteralByte.contract),
    (("encoder_push_outgoing_bits" : PName), EncoderPushOutgoingBits.contract),
    (("heatshrink_encoder_reset" : PName), EncoderReset.contract),
    (("encoder_save_backlog" : PName), EncoderSaveBacklog.contract),
    (("heatshrink_encoder_sink" : PName), EncoderSink.contract),
    (("encoder_st_flush_bit_buffer" : PName), EncoderStFlushBitBuffer.contract),
    (("encoder_st_save_backlog" : PName), EncoderStSaveBacklog.contract),
    (("encoder_st_step_search" : PName), EncoderStStepSearch.contract),
    (("encoder_st_yield_br_index" : PName), EncoderStYieldBrIndex.contract),
    (("encoder_st_yield_br_length" : PName), EncoderStYieldBrLength.contract),
    (("encoder_st_yield_literal" : PName), EncoderStYieldLiteral.contract),
    (("encoder_st_yield_tag_bit" : PName), EncoderStYieldTagBit.contract),
    (("memcpy" : PName), Memcpy.contract),
    (("memmove" : PName), Memmove.contract),
    (("memset" : PName), Memset.contract)
  ]

/-- The library's globals and procedures as one program, for the
    per-procedure tasks: its
    table is the procedures' table, its globals the ones every driver
    declares.  It has no `main`; the drivers add theirs. -/
def library : Program :=
  { ints := LHL.Bench.Clib.Heatshrink.ints, arrays := LHL.Bench.Clib.Heatshrink.arrays,
    procs := LHL.Bench.Clib.Heatshrink.procs, main := "main" }

end LHL.Bench.Clib.Heatshrink.Specs
