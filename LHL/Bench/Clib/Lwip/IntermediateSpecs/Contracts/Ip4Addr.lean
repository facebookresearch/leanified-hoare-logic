-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.IntermediateSpecs.Models.Ip4

/-!
# Contracts of `ip4addr_aton` and `ip4addr_ntoa_r`

Both use the arena for their stack objects and release them, so `heap_top` is
back and only the memory at or above it may differ from the model's
(`AgreeBelow`). Everything they read or write for the caller lies below
`heap_top` (`BelowArena`), which is how the round trip lays them out.

`ip4addr_aton` is exact on every C string (`Ip4Model.ip4Aton`).
`ip4addr_ntoa_r` is stated for buffers of at least `IP4ADDR_STRLEN_MAX`
characters, where it never runs out of room: -/

namespace LHL.Bench.Clib.Lwip.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip.TCB
/-- The C string at `p`, its NUL included, lies below the arena. -/
def TextBelowArena (state : Globals) (p : Int) : Prop :=
  BelowArena state p ((textAt state p).length + 1)

namespace Ip4Aton

/-- ip4_addr.c:144-258. `parts[4]` is four arena cells, released on return. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [cp, addr] =>
        TextBelowArena state cp ∧ 1 ≤ addr ∧ BelowArena state addr IP4_ADDR_CELLS ∧
          ArenaRoom state 4
    | _ => False
  post := fun args state result final =>
    match args with
    | [cp, addr] =>
        ∃ contents, final = withMemory state contents ∧
          match Ip4Model.ip4Aton (textAt state cp) with
          | some val =>
              result = 1 ∧
                AgreeBelow contents ((memory state).set addr.toNat (htonl val))
                  (state.vars "heap_top")
          | none => result = 0 ∧ AgreeBelow contents (memory state) (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Ip4Aton

namespace Ip4Ntoa

/-- ip4_addr.c:284-321. `s_addr` (four byte cells) and `inv[3]` are seven
arena cells, released on return. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [addr, buf, buflen] =>
        BelowArena state addr IP4_ADDR_CELLS ∧ BelowArena state buf IP4ADDR_STRLEN_MAX ∧
          IP4ADDR_STRLEN_MAX ≤ buflen ∧ buflen < 2147483648 ∧ ArenaRoom state 7
    | _ => False
  post := fun args state result final =>
    match args with
    | [addr, buf, _] =>
        result = buf ∧ ∃ contents, final = withMemory state contents ∧
          AgreeBelow contents
            (writeBlock (memory state) buf (Ip4Model.ip4Text (cell state addr) ++ [0]))
            (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Ip4Ntoa

end LHL.Bench.Clib.Lwip.IntermediateSpecs
