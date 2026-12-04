-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwjson.Code
import LHL.Bench.Clib.Lwjson.Defs.Utils
import LHL.Bench.Clib.Hard.Memory

/-!
# The JSON unescaping model

JSON strings (RFC 8259, section 7): inside a string, `\` starts an escape
sequence. `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r` and `\t` stand for the
characters `"`, `\`, `/`, backspace (8), form feed (12), line feed (10),
carriage return (13) and tab (9); `\uXXXX`, four hexadecimal digits of
either case, stands for the UTF-16 code unit `XXXX`. A high surrogate
(`D800`-`DBFF`) must be followed at once by a `\uXXXX` low surrogate
(`DC00`-`DFFF`), the pair standing for the code point
`0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)`; a low surrogate alone is
invalid, as is any other character after `\`, or a sequence cut short. Every
other byte stands for itself. Code points are written in UTF-8 (RFC 3629,
section 3).

`jsonEscape w` decodes the escape sequence that starts `w`: the number of
characters it takes and the bytes it stands for. `unescapePieces s` cuts the
string body `s` into what each of its characters or escape sequences stands
for, up to the end (`true`) or to the first invalid escape sequence
(`false`). `fitPrefix cap pieces` is how many of the pieces, in order, fit
in `cap` bytes.
-/

namespace LHL.Bench.Clib.Lwjson.IntermediateSpecs

/-- The value of a hexadecimal digit of either case. -/
def hexValue? (c : Int) : Option Int :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

/-- `prv_hex_val`'s result: the digit's value, or -1 as an `int`'s 32-bit
pattern. -/
def hexValResult (c : Int) : Int := (hexValue? c).getD (2 ^ 32 - 1)

/-- The value of the longest prefix of hexadecimal digits of `cs`. -/
def hexPrefixValue (cs : List Int) : Int :=
  ((cs.takeWhile fun c => (hexValue? c).isSome).map fun c => (hexValue? c).getD 0).foldl
    (fun acc d => 16 * acc + d) 0

/-- The value of four hexadecimal digits. -/
def hex4 (cs : List Int) : Option Int :=
  if cs.length = 4 ∧ cs.all (fun c => (hexValue? c).isSome) then some (hexPrefixValue cs) else none

/-- The UTF-8 encoding of a code point (no check for surrogates); nothing
above `0x10FFFF`. -/
def utf8Encode (cp : Int) : List Int :=
  if cp < 0x80 then [cp]
  else if cp < 0x800 then [0xC0 + cp / 0x40, 0x80 + cp % 0x40]
  else if cp < 0x10000 then [0xE0 + cp / 0x1000, 0x80 + cp / 0x40 % 0x40, 0x80 + cp % 0x40]
  else if cp ≤ 0x10FFFF then
    [0xF0 + cp / 0x40000, 0x80 + cp / 0x1000 % 0x40, 0x80 + cp / 0x40 % 0x40, 0x80 + cp % 0x40]
  else []

def isHighSurrogate (u : Int) : Bool := decide (0xD800 ≤ u ∧ u ≤ 0xDBFF)

def isLowSurrogate (u : Int) : Bool := decide (0xDC00 ≤ u ∧ u ≤ 0xDFFF)

/-- What `\c` stands for, for the eight one-character escapes. -/
def simpleEscape (c : Int) : Option Int :=
  if c = 34 then some 34        -- \"
  else if c = 92 then some 92   -- \\
  else if c = 47 then some 47   -- \/
  else if c = 98 then some 8    -- \b
  else if c = 102 then some 12  -- \f
  else if c = 110 then some 10  -- \n
  else if c = 114 then some 13  -- \r
  else if c = 116 then some 9   -- \t
  else none

/-- The escape sequence at the start of `w`: the characters it takes and the
UTF-8 bytes it stands for, or `none` when it is invalid or cut short. -/
def jsonEscape (w : List Int) : Option (Nat × List Int) :=
  if w.take 2 = [92, 117] then
    match hex4 ((w.drop 2).take 4) with
    | none => none
    | some hi =>
        if isHighSurrogate hi then
          if (w.drop 6).take 2 = [92, 117] then
            match hex4 ((w.drop 8).take 4) with
            | some lo =>
                if isLowSurrogate lo then
                  some (12, utf8Encode (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)))
                else none
            | none => none
          else none
        else if isLowSurrogate hi then none
        else some (6, utf8Encode hi)
  else
    match w with
    | 92 :: c :: _ => (simpleEscape c).map fun b => (2, [b])
    | _ => none

/-- `w` starts with `\u` and four hexadecimal digits: the decoder of the C
then records 6 characters consumed even when the sequence turns out invalid
(a quirk of the code, kept). -/
def startsWithUHex4 (w : List Int) : Bool :=
  w.take 2 = [92, 117] && (hex4 ((w.drop 2).take 4)).isSome

theorem jsonEscape_consumed {w : List Int} {n : Nat} {bytes : List Int}
    (h : jsonEscape w = some (n, bytes)) : 2 ≤ n := by
  unfold jsonEscape at h
  repeat (first | split at h | simp_all | omega)

/-- What each character or escape sequence of a string body stands for, up
to the end (`true`) or to the first invalid escape sequence (`false`). -/
def unescapePieces : List Int → List (List Int) × Bool
  | [] => ([], true)
  | c :: rest =>
      if c = 92 then
        match h : jsonEscape (c :: rest) with
        | some (n, bytes) =>
            have : n ≥ 2 := jsonEscape_consumed h
            let (pieces, ok) := unescapePieces ((c :: rest).drop n)
            (bytes :: pieces, ok)
        | none => ([], false)
      else
        let (pieces, ok) := unescapePieces rest
        ([c] :: pieces, ok)
termination_by s => s.length
decreasing_by all_goals simp_wf; all_goals omega

/-- The pieces, in order, that fit in `cap` bytes together. -/
def fitPrefix (cap : Int) : List (List Int) → List (List Int)
  | [] => []
  | p :: ps => if p.length ≤ cap then p :: fitPrefix (cap - p.length) ps else []

end LHL.Bench.Clib.Lwjson.IntermediateSpecs
