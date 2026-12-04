-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.IntermediateSpecs.Models.Htonl

/-!
# The IPv4 conversions as pure functions

`ip4Text` is what `ip4addr_ntoa_r` prints, stated by what it means: the bytes
of the `u32_t` cell in memory order, each in decimal without leading zeros,
separated by dots. A text is the list of the string's characters before its NUL; reading past its
end reads the NUL (`headD 0`), as the code never reads past it.
-/

namespace LHL.Bench.Clib.Lwip.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip.TCB
namespace Ip4Model

/-! ## `ip4addr_ntoa_r` -/

/-- The decimal digits of a byte `b`, most significant first, without leading
zeros (one digit for 0). -/
def decimal (b : Int) : List Int :=
  if b < 10 then [48 + b]
  else if b < 100 then [48 + b / 10, 48 + b % 10]
  else [48 + b / 100, 48 + b / 10 % 10, 48 + b % 10]

/-- Each byte in decimal followed
by a dot. -/
def dotted (word : Int) : List Int :=
  (wordBytes word).flatMap fun b => decimal b ++ [46]

/-- The text of the `u32_t` cell `word`: `dotted` without its last dot, which
`*--rp = 0` (ip4_addr.c:318) overwrites with the NUL. -/
def ip4Text (word : Int) : List Int := (dotted word).dropLast

/-! ## `ip4addr_aton` -/

/-- ip4_addr.c:174-186, the digits of one part in base `base` from the value
`val`: the value and the text from the first character that ends the part. -/
def digits (base : Int) : Int → List Int → Int × List Int
  | val, [] => (val, [])
  | val, c :: rest =>
      if isDigitB c then
        if base = 8 ∧ BV.relation 32 .ule 8 (BV.norm 32 (c - 48)) = true then (val, c :: rest)
        else
          digits base
            (BV.binaryTotal 32 .add (BV.binaryTotal 32 .mul val base) (BV.norm 32 (c - 48))) rest
      else if base = 16 ∧ isXDigitB c = true then
        digits base
          (BV.binaryTotal 32 .or (BV.binaryTotal 32 .shl val 4)
            (BV.norm 32 (c + 10 - if isLowerB c then 97 else 65))) rest
      else (val, c :: rest)

/-- ip4_addr.c:160-186, one part from its first character: `none` when that is
not a digit (`return 0`); otherwise the part's value and the text after it. A
leading `0` selects octal, `0x`/`0X` hexadecimal. -/
def part (rest : List Int) : Option (Int × List Int) :=
  let c := rest.headD 0
  if !isDigitB c then none
  else if c = 48 then
    let c1 := rest.tail.headD 0
    if c1 = 120 ∨ c1 = 88 then some (digits 16 0 rest.tail.tail)
    else some (digits 8 0 rest.tail)
  else some (digits 10 0 rest)

/-- ip4_addr.c:153-201, the `for (;;)` over the parts, from the values `parts`
stored so far: the values stored, the last part's value and the text after
it, or `none` on `return 0`. A fourth dot returns 0, so `fuel = 4 - parts.length`
always suffices. -/
def partsLoop : Nat → List Int → List Int → Option (List Int × Int × List Int)
  | 0, _, _ => none
  | fuel + 1, parts, rest =>
      match part rest with
      | none => none
      | some (val, rest') =>
          if rest'.headD 0 = 46 then
            if 3 ≤ parts.length then none
            else partsLoop fuel (parts ++ [val]) rest'.tail
          else some (parts, val, rest')

/-- ip4_addr.c:213-253, `switch (pp - parts + 1)`: the address from the parts
before the last and the last one, or `none` on `return 0`. -/
def concoct (parts : List Int) (val : Int) : Option Int :=
  let p (j : Nat) : Int := parts.getD j 0
  let big (bound value : Int) : Bool := BV.relation 32 .ult bound value
  let shl (value : Int) (count : Int) : Int := BV.binaryTotal 32 .shl value count
  let bor (left right : Int) : Int := BV.binaryTotal 32 .or left right
  match parts.length with
  | 0 => some val
  | 1 =>
      if big 0xffffff val then none
      else if big 0xff (p 0) then none
      else some (bor val (shl (p 0) 24))
  | 2 =>
      if big 0xffff val then none
      else if big 0xff (p 0) || big 0xff (p 1) then none
      else some (bor val (bor (shl (p 0) 24) (shl (p 1) 16)))
  | 3 =>
      if big 0xff val then none
      else if big 0xff (p 0) || big 0xff (p 1) || big 0xff (p 2) then none
      else some (bor val (bor (bor (shl (p 0) 24) (shl (p 1) 16)) (shl (p 2) 8)))
  | _ => some val

/-- ip4_addr.c:144-258 on the text `text`: `some val` when it returns 1 and
stores `lwip_htonl(val)`, `none` when it returns 0. -/
def ip4Aton (text : List Int) : Option Int :=
  match partsLoop 4 [] text with
  | none => none
  | some (parts, val, rest) =>
      let c := rest.headD 0
      if c ≠ 0 ∧ isSpaceB c = false then none else concoct parts val

end Ip4Model

end LHL.Bench.Clib.Lwip.IntermediateSpecs
