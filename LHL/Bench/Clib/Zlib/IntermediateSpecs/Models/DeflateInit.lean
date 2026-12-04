-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateInit2

/-!
# `deflateInit`: definitions

The definitions filed under `DeflateInit` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateInit.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def outcome (state : Globals) (strm level version streamSize : Int) : Int × Globals :=
  DeflateInit2.outcome state strm level Constants.Z_DEFLATED 15 8
    Constants.Z_DEFAULT_STRATEGY version streamSize
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit
end
