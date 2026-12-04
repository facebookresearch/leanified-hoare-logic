/-
  SPDX-License-Identifier: Apache-2.0

  Sanity checks of the lwIP contracts' definitions (not imported by any
  task): the examples of the Leanified library, and the models on a few
  inputs.
-/
import LHL.Bench.Clib.Lwip.Contracts

namespace LHL.Bench.Clib.Lwip

open LHL.Bench.Clib.Lwip.TCB LHL.Bench.Clib.Lwip.IntermediateSpecs

/-- The characters of a string, as cells. -/
def cells (s : String) : List Int := s.toList.map fun c => (c.toNat : Int)

example : StaticMemory.image.length = StaticMemory.firstFree.toNat := by decide

/-- `1:2:3:4:5:6:7:0` reaches the read past the object; `1::` does not. -/
example : NtoaReadsPastAddress [0x02000100, 0x04000300, 0x06000500, 0x00000700] := by
  unfold NtoaReadsPastAddress; decide

example : ¬ NtoaReadsPastAddress [0x00000100, 0, 0, 0] := by
  unfold NtoaReadsPastAddress; decide

example : htonl 0x04030201 = 0x01020304 := by decide
example : htonl 0xFFFF = IP4_MAPPED_WORD2 := by decide

example : Ip4Model.ip4Text 0x0100A8C0 = cells "192.168.0.1" := by decide

example : Ip4Model.ip4Aton (cells "192.168.0.1") = some 0xC0A80001 := by decide
example : Ip4Model.ip4Aton (cells "0x7f.1") = some 0x7F000001 := by decide
example : Ip4Model.ip4Aton (cells "1.2.3.256") = none := by decide

example : Ip6Model.ip6Text [0, 0, 0, 0x01000000] = cells "::1" := by decide
example : Ip6Model.ip6Text [0, 0, IP4_MAPPED_WORD2, 0x04030201] = cells "::FFFF:1.2.3.4" := by
  decide

example : Ip6Model.ip6Aton (cells "::1") [7, 7, 7, 7] = (1, [0, 0, 0, 0x01000000]) := by
  decide +kernel

end LHL.Bench.Clib.Lwip
