-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code

/-
Logical-cell layout of heatshrink's two coder structures, its result codes and
its state numbers, in the static configuration.

Source: Input buffer 32, window 8 bits, lookahead 4 bits, `HEATSHRINK_USE_INDEX` 1),
heatshrink_decoder.h:44-67, heatshrink_encoder.h:46-78, and the enums of both
headers and both `.c` files. Declaration order is preserved; every scalar and
every array element occupies one cell, so the `int16_t index[512]` of
`struct hs_index` is 512 cells holding 16-bit patterns.
-/

namespace LHL.Bench.Clib.Heatshrink

open LHL LHL.Bench.Clib
/-! ## Static configuration (heatshrink_config.h:15-17) -/

def INPUT_BUFFER_SIZE : Int := 32
/-- `HEATSHRINK_LITERAL_MARKER`, `HEATSHRINK_BACKREF_MARKER` (heatshrink_common.h:17-18). -/
def LITERAL_MARKER : Int := 1
def BACKREF_MARKER : Int := 0

/-- `NO_BITS` and `MATCH_NOT_FOUND`, both `(uint16_t)-1`. -/
def NO_BITS : Int := 65535
def MATCH_NOT_FOUND : Int := 65535

/-! ## Decoder -/

namespace Decoder

/-- `HSD_state` (heatshrink_decoder.c:6-14). -/
def TAG_BIT : Int := 0
def YIELD_LITERAL : Int := 1
def BACKREF_INDEX_MSB : Int := 2
def BACKREF_INDEX_LSB : Int := 3
def BACKREF_COUNT_MSB : Int := 4
def BACKREF_COUNT_LSB : Int := 5
def YIELD_BACKREF : Int := 6

/-- `HSD_sink_res`, `HSD_poll_res`, `HSD_finish_res` (heatshrink_decoder.h:9-26). -/
def SINK_OK : Int := 0
def SINK_FULL : Int := 1
def POLL_EMPTY : Int := 0
def POLL_MORE : Int := 1
def FINISH_DONE : Int := 0
def FINISH_MORE : Int := 1
/-! `heatshrink_decoder` (heatshrink_decoder.h:44-67). -/
/-- The input buffer (32 cells), then the window (256 cells). -/
def buffers : Int := 8
def buffersCells : Int := 256 + INPUT_BUFFER_SIZE
def size : Int := buffers + buffersCells

end Decoder

/-! ## Encoder -/

namespace Encoder

/-- `HSE_state` (heatshrink_encoder.c:6-17). -/
def NOT_FULL : Int := 0
def FILLED : Int := 1
def SEARCH : Int := 2
def YIELD_TAG_BIT : Int := 3
def YIELD_LITERAL : Int := 4
def YIELD_BR_INDEX : Int := 5
def YIELD_BR_LENGTH : Int := 6
def SAVE_BACKLOG : Int := 7
def FLUSH_BITS : Int := 8
def DONE : Int := 9

/-- `FLAG_IS_FINISHING` (heatshrink_encoder.c:43-45). -/
def FLAG_IS_FINISHING : Int := 1

/-- `HSE_sink_res`, `HSE_poll_res`, `HSE_finish_res` (heatshrink_encoder.h:9-26). -/
def SINK_OK : Int := 0
def SINK_ERROR_MISUSE : Int := -2
def POLL_EMPTY : Int := 0
def POLL_MORE : Int := 1
def FINISH_DONE : Int := 0
def FINISH_MORE : Int := 1
/-! `heatshrink_encoder` (heatshrink_encoder.h:52-78), static, with index. -/
/-- `struct hs_index search_index`: `size`, then `index[2 << 8]`. -/
def searchIndex : Int := 10
def index : Int := searchIndex + 1
def indexCells : Int := 512
/-- `uint8_t buffer[2 << 8]`: the backlog (256 cells), then the input (256). -/
def buffer : Int := index + indexCells
def bufferCells : Int := 512
def size : Int := buffer + bufferCells

end Encoder

end LHL.Bench.Clib.Heatshrink
