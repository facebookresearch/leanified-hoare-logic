-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.IntermediateSpecs.Models.Ip6
import LHL.Bench.Clib.Lwip.IntermediateSpecs.Contracts.Ip4Addr

/-!
# Contracts of `ip6addr_aton` and `ip6addr_ntoa_r`

As for IPv4: stack objects in the arena, released on return, the caller's data
below `heap_top`, memory agreeing with the model's below it.

`ip6addr_aton` is exact on every C string and every content of the object
(`Ip6Model.ip6Aton`), for a non-null object apart from the string (its writes
are interleaved with the reads). `ip6addr_ntoa_r` asks, as the claim does,
that the address is not one of `NtoaReadsPastAddress` (it would read the cell
after the object), a buffer of at least `IP6ADDR_STRLEN_MAX` characters apart
from the address, and the literal `"::FFFF:"` in place (the static image).
-/

namespace LHL.Bench.Clib.Lwip.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip.TCB
namespace Ip6Aton

/-- ip6_addr.c:71-207. The embedded IPv4 address uses one arena cell (`ip4`)
and `ip4addr_aton`'s four. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [cp, addr] =>
        TextBelowArena state cp ∧ 1 ≤ addr ∧ BelowArena state addr IP6_ADDR_CELLS ∧
          Disjoint cp ((textAt state cp).length + 1) addr IP6_ADDR_CELLS ∧ ArenaRoom state 5
    | _ => False
  post := fun args state result final =>
    match args with
    | [cp, addr] =>
        let parsed := Ip6Model.ip6Aton (textAt state cp) (region state addr IP6_ADDR_CELLS)
        result = parsed.1 ∧ ∃ contents, final = withMemory state contents ∧
          AgreeBelow contents (writeBlock (memory state) addr parsed.2) (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Ip6Aton

namespace Ip6Ntoa

/-- ip6_addr.c:233-353. The IPv4-mapped branch uses one arena cell (`addr4`)
and `ip4addr_ntoa_r`'s seven. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [addr, buf, buflen] =>
        BelowArena state addr IP6_ADDR_CELLS ∧
          ¬ NtoaReadsPastAddress (region state addr IP6_ADDR_CELLS) ∧
          StaticMemory.firstFree ≤ buf ∧ BelowArena state buf IP6ADDR_STRLEN_MAX ∧
          Disjoint addr IP6_ADDR_CELLS buf IP6ADDR_STRLEN_MAX ∧
          (memory state).take StaticMemory.image.length = StaticMemory.image ∧
          IP6ADDR_STRLEN_MAX ≤ buflen ∧ buflen < 2147483648 ∧ ArenaRoom state 8
    | _ => False
  post := fun args state result final =>
    match args with
    | [addr, buf, _] =>
        result = buf ∧ ∃ contents, final = withMemory state contents ∧
          AgreeBelow contents
            (writeBlock (memory state) buf
              (Ip6Model.ip6Text (region state addr IP6_ADDR_CELLS) ++ [0]))
            (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Ip6Ntoa

end LHL.Bench.Clib.Lwip.IntermediateSpecs
