-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.IntermediateSpecs.Models.Ip4

/-!
# The IPv6 conversions as pure functions

`ip6Text` is what `ip6addr_ntoa_r` prints: `ip6Aton` is what `ip6addr_aton` computes on a C string and the
four cells of the address object, mirroring the transcription
(`Code/Ip6Addr.lean`) statement by statement with its `BitVec` operations.
The models of `ip6addr_aton` assume a non-null `addr`, and track the object's four cells: `addr_index` stays the half
of `current_block_index`, at most 3 when a cell is written.
-/

namespace LHL.Bench.Clib.Lwip.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip.TCB
namespace Ip6Model

/-! ## `ip6addr_ntoa_r` -/

/-- `lwip_xchar(x)` for a nibble `x`: `'0'`-`'9'`, then `'A'`-`'F'`. -/
def xchar (x : Int) : Int := if x < 10 then 48 + x else 55 + x

/-- The hexadecimal digits of a group `v < 65536`, upper case, without leading
zeros (one digit for 0): ip6_addr.c:315-347. -/
def hexDigits (v : Int) : List Int :=
  (if v < 4096 then [] else [xchar (v / 4096 % 16)]) ++
    (if v < 256 then [] else [xchar (v / 256 % 16)]) ++
    (if v < 16 then [] else [xchar (v / 16 % 16)]) ++ [xchar (v % 16)]

/-- The characters written
(`buf[0..i)`) and `empty_block_flag`. -/
structure NtoaSt where
  out : List Int
  flag : Int
  deriving Repr, DecidableEq

/-- At `j = 7` the
look-ahead reads `g 8`, the word after the object, which the contract rules
out (`TCB.NtoaReadsPastAddress`). -/
def block (g : Nat → Int) (j : Nat) (st : NtoaSt) : NtoaSt ⊕ List Int :=
  let v := g j
  let print (flag : Int) : NtoaSt :=
    ⟨st.out ++ (if 0 < j then [58] else []) ++ hexDigits v, flag⟩
  if v = 0 then
    if j = 7 ∧ st.flag = 1 then .inr (st.out ++ [58])
    else if st.flag = 0 then
      if g (j + 1) = 0 then .inl ⟨st.out ++ [58], 1⟩ else .inl (print 0)
    else if st.flag = 1 then .inl st
    else .inl (print st.flag)
  else .inl (print (if st.flag = 1 then 2 else st.flag))

/-- The text it
leaves in `buf[0..i)`. -/
def blocksFrom (g : Nat → Int) : Nat → Nat → NtoaSt → List Int
  | 0, _, st => st.out
  | k + 1, j, st =>
      match block g j st with
      | .inl next => blocksFrom g k (j + 1) next
      | .inr out => out

/-- `ip6_addr_isipv4mappedipv6` (ip6_addr.h:225) on the four cells. -/
def isMapped (words : List Int) : Prop :=
  words.getD 0 0 = 0 ∧ words.getD 1 0 = 0 ∧ words.getD 2 0 = IP4_MAPPED_WORD2

instance (words : List Int) : Decidable (isMapped words) := by
  unfold isMapped; infer_instance

/-- `"::FFFF:"`, the literal without its NUL. -/
def mappedPrefix : List Int := StaticMemory.ip4MappedHeader.take 7

/-- The text `ip6addr_ntoa_r` prints for the address whose cells are `words`. -/
def ip6Text (words : List Int) : List Int :=
  if isMapped words then mappedPrefix ++ Ip4Model.ip4Text (words.getD 3 0)
  else blocksFrom (ip6Group words) 8 0 ⟨[], 0⟩

/-! ## `ip6addr_aton` -/

structure AtonSt where
  addrIndex : Int
  /-- `current_block_index` -/
  cbi : Int
  /-- `current_block_value` -/
  cbv : Int
  zeroBlocks : Int
  cells : List Int
  deriving Repr, DecidableEq

/-- ip6_addr.c:82-101, from `zero_blocks = zb`: -/
def countColons : Int → List Int → Option (Int × Int)
  | zb, [] => some (zb, 0)
  | zb, c :: rest =>
      if c = 58 then countColons (BV.binaryTotal 32 .sub zb 1) rest
      else if c = 46 then
        if zb = 5 ∨ zb = 2 then some (BV.binaryTotal 32 .sub zb 1, 1) else none
      else if isXDigitB c then countColons zb rest
      else some (zb, 0)

/-- ip6_addr.c:110-115 and 174-179: the finished block into the cells. -/
def storeBlock (st : AtonSt) : AtonSt :=
  if BV.binaryTotal 32 .and st.cbi 1 ≠ 0 then
    { st with
      cells := st.cells.set st.addrIndex.toNat
        (BV.binaryTotal 32 .or (st.cells.getD st.addrIndex.toNat 0) st.cbv)
      addrIndex := BV.binaryTotal 32 .add st.addrIndex 1 }
  else
    { st with cells := st.cells.set st.addrIndex.toNat (BV.binaryTotal 32 .shl st.cbv 16) }

/-- ip6_addr.c:107-116, at a colon: the finished block stored and the block
index advanced. -/
def afterColon (st : AtonSt) : AtonSt :=
  let stored := storeBlock st
  { stored with cbi := BV.binaryTotal 32 .add stored.cbi 1 }

/-- The
state after them, or the cells when a pass returns 0 (`address too long`). -/
def zeroRun : Nat → AtonSt → Except (List Int) AtonSt
  | 0, st => .ok st
  | k + 1, st =>
      let st1 :=
        if BV.binaryTotal 32 .and st.cbi 1 ≠ 0 then
          { st with addrIndex := BV.binaryTotal 32 .add st.addrIndex 1 }
        else { st with cells := st.cells.set st.addrIndex.toNat 0 }
      let st2 :=
        { st1 with
          cbi := BV.binaryTotal 32 .add st1.cbi 1
          zeroBlocks := BV.binaryTotal 32 .sub st.zeroBlocks 1 }
      if BV.relation 32 .ult 7 st2.cbi then .error st2.cells else zeroRun k st2

/-- ip6_addr.c:162-166, a hexadecimal digit `c` into the block. -/
def addDigit (st : AtonSt) (c : Int) : AtonSt :=
  let digit :=
    if isDigitB c then BV.norm 32 (c - 48)
    else if isLowerB c then BV.norm 32 (10 + (c - 97))
    else BV.norm 32 (10 + (c - 65))
  { st with cbv := BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl st.cbv 4) digit }

/-- A `return 0` from inside it, with the cells as
they were then, or leaving it, by a stop character, the NUL, or the `goto` of
the embedded IPv4 address (`jumped`). -/
inductive ParseEnd where
  | ret0 (cells : List Int)
  | done (st : AtonSt) (jumped : Bool)
  deriving Repr, DecidableEq

/-- `check` is `check_ipv4_mapped`. -/
def parse (check : Int) (st : AtonSt) : List Int → ParseEnd
  | [] => .done st false
  | c :: rest =>
      if c = 58 then
        let st2 := afterColon st
        let mapped := if check ≠ 0 ∧ st2.cbi = (6 : Int) then Ip4Model.ip4Aton rest else none
        match mapped with
        | some val =>
            .done
              { st2 with
                cells := st2.cells.set 3 (htonl (htonl val))
                cbi := BV.binaryTotal 32 .add st2.cbi 1 } true
        | none =>
            let st3 := { st2 with cbv := 0 }
            if BV.relation 32 .ult 7 st3.cbi then .ret0 st3.cells
            else
              match rest with
              | [] => parse check st3 []
              | c2 :: rest2 =>
                  if c2 = 58 then
                    if rest2.headD 0 = 58 then .ret0 st3.cells
                    else
                      match zeroRun (BV.norm 32 st3.zeroBlocks).toNat st3 with
                      | .error cells => .ret0 cells
                      | .ok st4 => parse check st4 rest2
                  else parse check st3 (c2 :: rest2)
      else if isXDigitB c then parse check (addDigit st c) rest
      else .done st false

/-- ip6_addr.c:71-207 on the text `text` and the object's cells `cells`: the
result and the cells it leaves. -/
def ip6Aton (text cells : List Int) : Int × List Int :=
  match countColons 8 text with
  | none => (0, cells)
  | some (zb, check) =>
      match parse check ⟨0, 0, 0, zb, cells⟩ text with
      | .ret0 cells' => (0, cells')
      | .done st jumped =>
          let last := if jumped then st else storeBlock st
          (if last.cbi = 7 then 1 else 0, last.cells.map htonl)

end Ip6Model

end LHL.Bench.Clib.Lwip.IntermediateSpecs
