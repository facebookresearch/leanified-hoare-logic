-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateInit2

/-!
# `inflateInit`: definitions

The definitions filed under `InflateInit` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InflateInit.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def outcome (state : Globals) (strm version streamSize : Int) : Int × Globals :=
  InflateInit2.outcome state strm
    LHL.Bench.Clib.Zlib.InflateInit.defaultWindowBits version streamSize
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit
end
