-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Skeetoscratch.Code
import LHL.Bench.Clib.Skeetoscratch.Defs.Urldecode
import LHL.Bench.Clib.Hard.Memory

/-!
# The RFC 1035 name model

RFC 1035, section 3.1: a domain name is a sequence of labels, each a length
byte followed by that many bytes. The dotted text name splits on '.' into
labels (`a..b` has an empty label between the dots, a leading or trailing dot
an empty first or last one); the encoding is the labels, each after its
length byte, without the terminating root label. The length byte is the
label's length modulo 256: the code keeps the low byte of a longer label's
length.
-/

namespace LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs

/-- The labels of a dotted name: its bytes split at each '.' (46). -/
def labels : List Int → List (List Int)
  | [] => [[]]
  | c :: rest =>
      if c = 46 then [] :: labels rest
      else match labels rest with
        | l :: ls => (c :: l) :: ls
        | [] => [[c]]

/-- The length-prefixed labels of a dotted name. -/
def rfc1035 (name : List Int) : List Int :=
  (labels name).flatMap fun l => ((l.length % 256 : Nat) : Int) :: l

end LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs
