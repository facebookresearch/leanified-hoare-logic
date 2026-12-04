-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Toybox.Code
import LHL.Bench.Clib.Toybox.IntermediateSpecs.Models.Lib

/-!
# Contracts of the toybox routines
-/

namespace LHL.Bench.Clib.Toybox.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Isdigit

/-- `isdigit(c)` on an `int`: 1 for an ASCII digit, 0 otherwise. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = (if isAsciiDigit c then 1 else 0) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isdigit

namespace Utf8towc

/-- lib.c:378-404. `utf8towc(wc, str, len)` on the bytes `[str, str + len)`,
`len ≥ 1` (with `len = 0` the code reads past the buffer: its count only
stops it after wrapping): the result is `utf8Decode`'s on the bytes it may
look at (at most four); on success the value is stored in `*wc`, on an
error nothing is written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [wc, str, len] =>
        FitsU 32 len ∧ 1 ≤ len ∧ RegionValid state str (min len 4) ∧
          ByteString (region state str (min len 4)) ∧ RegionValid state wc 1
    | _ => False
  post := fun args state result final =>
    match args with
    | [wc, str, len] =>
        match utf8Decode (region state str (min len 4)) with
        | .ok (consumed, value) => result = consumed ∧ final = setCell state wc value
        | .error status => result = status ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Utf8towc

namespace OctalDeslash

/-- lib.c:1510-1532. `octal_deslash(s)` on a NUL-terminated string of bytes
at `s`, its NUL a byte too: the string
becomes `deslash` of it, NUL-terminated, written from `s`; the cells after
the new NUL, up to the old one, keep their bytes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [s] => ∃ length, CString state s length ∧ ByteString (region state s (length + 1))
    | _ => False
  post := fun args state final =>
    match args with
    | [s] =>
        ∀ length, CString state s length →
          final = withMemory state
            (writeBlock (memory state) s (deslash (region state s length) ++ [0]))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end OctalDeslash

end LHL.Bench.Clib.Toybox.IntermediateSpecs
