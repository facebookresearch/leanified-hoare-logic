-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Mynewt.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The base-62 model

`base62_encode` reads its input as one big-endian base-256 number and
writes that number in base 62, most significant digit first, with the
digits `0-9A-Za-z`: the encoding is value-based, so leading zero bytes are
dropped and any non-empty all-zero input is the single digit `0`; the empty
input is the empty text.
-/

namespace LHL.Bench.Clib.Mynewt.IntermediateSpecs

/-- The base-62 digit characters, `0-9A-Za-z`. -/
def base62Alphabet : List Int :=
  "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toList.map
    (fun c => (c.toNat : Int))

/-- The value of big-endian base-256 digits. -/
def bigEndianValue (bytes : List Int) : Nat := bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The base-62 digits of `n`, most significant first; none for 0. -/
def base62Digits (n : Nat) : List Nat :=
  if n = 0 then [] else base62Digits (n / 62) ++ [n % 62]
termination_by n
decreasing_by omega

/-- The base-62 text of the bytes `data`. -/
def base62Text (data : List Int) : List Int :=
  if data = [] then []
  else
    let digits := base62Digits (bigEndianValue data)
    (if digits = [] then [0] else digits).map (fun d => base62Alphabet.getD d 0)

end LHL.Bench.Clib.Mynewt.IntermediateSpecs
