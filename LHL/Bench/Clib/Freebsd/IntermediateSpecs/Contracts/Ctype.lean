-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Ctype

/-! Each takes an `int` and returns 1 when it is in the class, 0 otherwise;
nothing changes.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Isspace

/-- ctype.h:42-46. `isspace(c)`: `truth (isSpace c)`. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = truth (isSpace c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isspace

namespace Isascii

/-- ctype.h:48-52. `isascii(c)`: `truth (isAscii c)`. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = truth (isAscii c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isascii

namespace Isupper

/-- ctype.h:54-58. `isupper(c)`: `truth (isUpper c)`. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = truth (isUpper c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isupper

namespace Islower

/-- ctype.h:60-64. `islower(c)`: `truth (isLower c)`. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = truth (isLower c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Islower

namespace Isalpha

/-- ctype.h:66-70. `isalpha(c)`: `truth (isAlpha c)`. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = truth (isAlpha c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isalpha

namespace Isdigit

/-- ctype.h:72-76. `isdigit(c)`: `truth (isDigit c)`. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = truth (isDigit c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isdigit

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
