-- SPDX-License-Identifier: Apache-2.0
/-
  Contracts of the sodium procedures, as a table: a proof may use it or not.

  Generated from the clib task statements (do not edit).
  Each procedure's contract is the one its own clib task states (or, without
  a task of its own, the one its callers assume).  `specContracts F
  contractTable` is a contract table (`LHL/Logic/Tables.lean`).
-/
import LHL.Bench.Clib.Sodium.Contracts

namespace LHL.Bench.Clib.Sodium.Specs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Sodium.IntermediateSpecs

/-- The contracts of the library's procedures, by procedure name. -/
def contractTable : List (PName × Contract) :=
  [
    (("arena_alloc" : PName), ArenaAlloc.contract),
    (("arena_reset" : PName), ArenaReset.contract),
    (("sodium_base642bin" : PName), Base642bin.contract),
    (("sodium_bin2base64" : PName), Bin2base64.contract),
    (("sodium_bin2hex" : PName), Bin2hex.contract),
    (("b64_byte_to_char" : PName), ByteToChar.contract),
    (("b64_byte_to_urlsafe_char" : PName), ByteToUrlsafeChar.contract),
    (("b64_char_to_byte" : PName), CharToByte.contract),
    (("sodium_base64_check_variant" : PName), CheckVariant.contract),
    (("sodium_base64_encoded_len" : PName), EncodedLen.contract),
    (("sodium_hex2bin" : PName), Hex2bin.contract),
    (("_sodium_base642bin_skip_padding" : PName), SkipPadding.contract),
    (("strlen" : PName), Strlen.contract),
    (("b64_urlsafe_char_to_byte" : PName), UrlsafeCharToByte.contract)
  ]

/-- The library's globals and procedures as one program, for the
    per-procedure tasks: its
    table is the procedures' table, its globals the ones every driver
    declares.  It has no `main`; the drivers add theirs. -/
def library : Program :=
  { ints := LHL.Bench.Clib.Sodium.ints, arrays := LHL.Bench.Clib.Sodium.arrays,
    procs := LHL.Bench.Clib.Sodium.procs, main := "main" }

end LHL.Bench.Clib.Sodium.Specs
