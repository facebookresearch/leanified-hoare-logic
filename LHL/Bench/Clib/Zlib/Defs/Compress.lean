-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Defs.InflateState
import LHL.Bench.Clib.Zlib.Defs.FixedTables
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.Defs.InflateInit

/-! Merged module (notes3/merge3.py) of: TreesStored, Uncompress, TreesFixed, TreesBuild, Inflate, DeflateInit, TreesDynamic, DeflateWindow, DeflateIO, TreesFlush, LongestMatch, DeflateHuff, DeflateRle, DeflateFast, DeflateSlow, Deflate, Compress. -/

section -- TreesStored
/-
Stored-block output primitives from trees.c.

Source: This is the
portion of `_tr_init` and `_tr_stored_block` reached by compression level zero.
The static-tree descriptor pointers are not consumed on that path and remain
zero until the compressed-tree path is transcribed.
-/

namespace LHL.Bench.Clib.Zlib.TreesStored

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.TreesStored
end -- TreesStored

section -- Uncompress
/-
One-buffer decompression wrappers.

Source: Control flow and data widths follow
the C. The local `z_stream`, `sourceLen`, and `buf[1]` are manual arena
allocations.
-/

namespace LHL.Bench.Clib.Zlib.Uncompress

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
/- The composed function below is unchanged. -/
end LHL.Bench.Clib.Zlib.Uncompress
end -- Uncompress

section -- TreesFixed
/-
Fixed-Huffman block emission from trees.c.

Source: The generated static literal and distance tables from `trees.h` are
recomputed by `static_ltree`'s canonical formulas, yielding the same reversed
codes without duplicating 318 constant pairs in the memory image.
-/

namespace LHL.Bench.Clib.Zlib.TreesFixed

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.TreesFixed
end -- TreesFixed

section -- TreesBuild
/-
Priority-heap maintenance and canonical-code generation for deflate trees.

Source: `ct_data` keeps the C
union layout: cell zero is frequency/code and cell one is dad/length.
-/

namespace LHL.Bench.Clib.Zlib.TreesBuild

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.TreesBuild
end -- TreesBuild

section -- Inflate
/-
The stored and fixed-Huffman paths through zlib's `inflate()` state machine.

Source: The transcription covers stored,
fixed-Huffman, and dynamic-Huffman blocks, including canonical table building,
LZ77 matches, register load/restore, counter updates, checksum validation, and
buffer-error selection.  Unsupported gzip/dictionary cases are rejected rather
than replaced by a simplified decoder.
-/

namespace LHL.Bench.Clib.Zlib.Inflate

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
/-! The
definitions and the generated benchmark program are unchanged. -/
end LHL.Bench.Clib.Zlib.Inflate
end -- Inflate

section -- DeflateInit
/-
Initialization and teardown of the deflate state.

Source: The allocator
maps each zlib allocation into the single monotone arena. Byte and `Pos`
elements each occupy one logical cell, independent of their C byte size.
-/

namespace LHL.Bench.Clib.Zlib.DeflateInit

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.DeflateInit
end -- DeflateInit

section -- TreesDynamic
/-
Bit-length tree scanning and transmission for dynamic DEFLATE blocks.

Source: This keeps zlib's repeat thresholds
and the RFC 1951 bit-length order. The shared static `order` array is identical
to `bl_order` and is read through the single memory image.
-/

namespace LHL.Bench.Clib.Zlib.TreesDynamic

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.TreesDynamic
end -- TreesDynamic

section -- DeflateWindow
/-
Input-window maintenance for deflate.

Source: The dead 16-bit-C `sizeof(int)`
branch is omitted under the benchmark's documented LP64 model. Hash updates,
window sliding, insertion order, and high-water zeroing follow the source.
-/

namespace LHL.Bench.Clib.Zlib.DeflateWindow

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.DeflateWindow
end -- DeflateWindow

section -- DeflateIO
namespace LHL.Bench.Clib.Zlib.DeflateIO

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.DeflateIO
end -- DeflateIO

section -- TreesFlush
/-
Block selection and emission from `_tr_flush_block`.

Source: Both candidate trees are built as
in zlib before the stored/static/dynamic size choice is made.
-/

namespace LHL.Bench.Clib.Zlib.TreesFlush

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.TreesFlush
end -- TreesFlush

section -- LongestMatch
/-
Longest hash-chain match search for deflate.

Source: The source unrolls byte
comparisons eight at a time; -/

namespace LHL.Bench.Clib.Zlib.LongestMatch

open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.LongestMatch
end -- LongestMatch

section -- DeflateHuff
/-
The `Z_HUFFMAN_ONLY` deflate engine.

Source: -/

namespace LHL.Bench.Clib.Zlib.DeflateHuff

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.DeflateHuff
end -- DeflateHuff

section -- DeflateRle
/-
The `Z_RLE` deflate engine.

Source: Its
stopping address, maximum match, tally operations, and flush behavior are
unchanged.
-/

namespace LHL.Bench.Clib.Zlib.DeflateRle

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.DeflateRle
end -- DeflateRle

section -- DeflateFast
/-
The levels 1--3 `deflate_fast` engine.

Source: Hash insertion, match lookup,
short-match literal fallback, insertion after accepted matches, and block flush
results retain the C ordering.
-/

namespace LHL.Bench.Clib.Zlib.DeflateFast

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.DeflateFast
end -- DeflateFast

section -- DeflateSlow
/-
The levels 4--9 `deflate_slow` engine.

Source: The one-byte lazy match,
filtered/too-far rejection, delayed literal, dictionary insertion range, and
flush ordering follow the source.
-/

namespace LHL.Bench.Clib.Zlib.DeflateSlow

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.DeflateSlow
end -- DeflateSlow

section -- Deflate
/-
The zlib-wrapper `deflate()` driver and stored-block engine.

Sources: The state machine, pending-buffer handling, direct stored-block
copy, window maintenance, wrapper header, Adler trailer, and dispatch to the
stored, fast, slow, RLE, and Huffman-only engines follow the C.
-/

namespace LHL.Bench.Clib.Zlib.Deflate

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.Deflate
end -- Deflate

section -- Compress
/-
Public one-buffer compression entry points from zlib 1.3.1.

Source: The local `z_stream` is allocated
manually in the common static arena. `compress2`, `compress`, and
`compressBound` retain the source control flow and integer widths.
-/

namespace LHL.Bench.Clib.Zlib.Compress

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
end LHL.Bench.Clib.Zlib.Compress
end -- Compress

namespace LHL.Bench.Clib.Zlib.Deflate.deflate

/-- The parameters of `deflate`. -/
def params : List GVar := ["strm", "flush"]

/-- The locals of `deflate`. -/
def locals : List GVar := ["checked", "state_ptr", "old_flush", "flush_rank", "old_rank", "header", "level_flags", "checksum", "bstate"]

/-- The caller's globals `γ` with the parameters set to `args` and the
locals to `0`. -/
def enter (γ : Globals) (args : List Int) : Globals := Globals.enter params locals γ args

/-- `final` with the parameters and locals set back to their values in
`caller`. -/
def exit (caller final : Globals) : Globals := Globals.exit params locals caller final

end LHL.Bench.Clib.Zlib.Deflate.deflate

namespace LHL.Bench.Clib.Zlib.DeflateSlow.deflateSlow

/-- The parameters of `deflateSlow`. -/
def params : List GVar := ["state_ptr", "flush"]

/-- The locals of `deflateSlow`. -/
def locals : List GVar := ["strm", "running", "hash_head", "match_len", "block_full", "max_insert", "inserting", "block_buf", "stored_len"]

/-- The caller's globals `γ` with the parameters set to `args` and the
locals to `0`. -/
def enter (γ : Globals) (args : List Int) : Globals := Globals.enter params locals γ args

/-- `final` with the parameters and locals set back to their values in
`caller`. -/
def exit (caller final : Globals) : Globals := Globals.exit params locals caller final

end LHL.Bench.Clib.Zlib.DeflateSlow.deflateSlow
