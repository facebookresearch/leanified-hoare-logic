-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.Defs.Layout

section
/-
Trusted computing base of the lwIP address-text round trip.

Everything `TCB.roundTripCorrect` mentions, and nothing else: memory regions,
the IPv4 and IPv6 pre- and postconditions, the two drivers, the function table
(the transcription in `LHL.Bench.Clib.Lwip.Code`) and the two programs.

Each driver is what a caller of the reentrant API does: print the address into
a buffer of the header's maximal text size, then, if the print succeeded, read
the text back into a second address object.

    char buf[IP4ADDR_STRLEN_MAX];       char buf[IP6ADDR_STRLEN_MAX];
    int res = 0;                        int res = 0;
    char *ret = ip4addr_ntoa_r(a, buf, IP4ADDR_STRLEN_MAX);   (resp. ip6)
    if (ret == buf) res = ip4addr_aton(buf, back);            (resp. ip6)

The claim: the print returns `buf`, the read returns 1, `back` holds the
address, the text and its NUL lie within `buf`, and nothing else below the
arena changes.

One set of IPv6 addresses is excluded (`NtoaReadsPastAddress`): those whose
last group is zero and in which no two adjacent groups are both zero. For
them `ip6addr_ntoa_r` looks ahead from the last group to a ninth one and reads
`addr->addr[4]`, the word after the object (ip6_addr.c:284), which C leaves
undefined.
-/

namespace LHL.Bench.Clib.Lwip.TCB

open LHL LHL.Bench.Clib
def memory (state : Globals) : List Int := state.arrs "mem"

def region (state : Globals) (base length : Int) : List Int :=
  (memory state).drop base.toNat |>.take length.toNat

def RegionValid (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ (memory state).length

/-- Values of C's `u32_t`. -/
def FitsU32 (value : Int) : Prop :=
  0 ≤ value ∧ value < 4294967296

def Disjoint (left leftLength right rightLength : Int) : Prop :=
  left + leftLength ≤ right ∨ right + rightLength ≤ left

def PairwiseDisjoint : List (Int × Int) → Prop
  | [] => True
  | (base, length) :: rest =>
      (∀ other ∈ rest, Disjoint base length other.1 other.2) ∧ PairwiseDisjoint rest

/-- Cells the stack objects need: at most eight live at once
(`ip6addr_ntoa_r`'s `addr4` and `ip4addr_ntoa_r`'s `s_addr` and `inv`). -/
def arenaCells : Int := 16

/-- `mem_cap` is the memory's length, the static literal is in place, and
the arena starts after it with room for the stack objects. -/
def MemoryReadyAt (state : Globals) (arenaBase : Int) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    StaticMemory.firstFree ≤ arenaBase ∧ arenaBase + arenaCells ≤ state.vars "mem_cap" ∧
    (memory state).take StaticMemory.image.length = StaticMemory.image

/-- A caller-owned region after the static data and below the arena. -/
def RegionBefore (state : Globals) (arenaBase base length : Int) : Prop :=
  StaticMemory.firstFree ≤ base ∧ RegionValid state base length ∧ base + length ≤ arenaBase

/-- The region holds a NUL: the text, up to its terminating NUL, fits in it. -/
def HoldsText (state : Globals) (base length : Int) : Prop :=
  (0 : Int) ∈ region state base length

/-- Every cell below the arena outside the `written` regions keeps its value. -/
def UnchangedBelow (state final : Globals) (arenaBase : Int) (written : List (Int × Int)) :
    Prop :=
  ∀ i : Nat, (i : Int) < arenaBase → (∀ r ∈ written, ¬ (r.1 ≤ i ∧ i < r.1 + r.2)) →
    (memory final).getD i 0 = (memory state).getD i 0

/-! ## IPv6 groups -/

/-- The four bytes of an `u32_t` cell in memory order: this host is
little-endian. -/
def wordBytes (word : Int) : List Int :=
  [word % 256, word / 256 % 256, word / 65536 % 256, word / 16777216 % 256]

/-- Group `j` (0 to 7) of the IPv6 address whose `ip6_addr_t` cells are
`words`: bytes `2j` and `2j+1` of the address in network order, which are
the half of `lwip_htonl(addr->addr[j / 2])` that ip6_addr.c:265-269 takes. -/
def ip6Group (words : List Int) (j : Nat) : Int :=
  let bytes := words.flatMap wordBytes
  bytes.getD (2 * j) 0 * 256 + bytes.getD (2 * j + 1) 0

/-- The addresses for which `ip6addr_ntoa_r` reads `addr->addr[4]`: at the
last group (`current_block_index == 7`) the group is zero and no `::` run has
started (`empty_block_flag == 0`), which happens exactly when no two adjacent
groups are both zero. -/
def NtoaReadsPastAddress (words : List Int) : Prop :=
  ip6Group words 7 = 0 ∧ ∀ j < 7, ¬ (ip6Group words j = 0 ∧ ip6Group words (j + 1) = 0)

/-! ## The drivers -/

/-! ## The claim -/

/-- Valid, disjoint regions for an address of `addrCells` `u32_t` cells, the
text buffer of `strlenMax` bytes and the second address. -/
def RegionsPre (state : Globals) (addrCells strlenMax : Int) : Prop :=
  let addr := state.vars "rt_addr"
  let buf := state.vars "rt_buf"
  let back := state.vars "rt_back"
  let arenaBase := state.vars "rt_arena_base"
  MemoryReadyAt state arenaBase ∧
    RegionBefore state arenaBase addr addrCells ∧
    RegionBefore state arenaBase buf strlenMax ∧
    RegionBefore state arenaBase back addrCells ∧
    PairwiseDisjoint [(addr, addrCells), (buf, strlenMax), (back, addrCells)] ∧
    ∀ word ∈ region state addr addrCells, FitsU32 word

def RoundTripPost (state final : Globals) (addrCells strlenMax : Int) : Prop :=
  let addr := state.vars "rt_addr"
  let buf := state.vars "rt_buf"
  let back := state.vars "rt_back"
  final.vars "rt_ret" = buf ∧ final.vars "rt_res" = 1 ∧
    region final back addrCells = region state addr addrCells ∧
    HoldsText final buf strlenMax ∧
    UnchangedBelow state final (state.vars "rt_arena_base")
      [(buf, strlenMax), (back, addrCells)]

/-- Every IPv4 address round-trips through a buffer of `IP4ADDR_STRLEN_MAX`. -/
def ip4RoundTrip : ProgramSpec where
  pre state := RegionsPre state IP4_ADDR_CELLS IP4ADDR_STRLEN_MAX
  post state final := RoundTripPost state final IP4_ADDR_CELLS IP4ADDR_STRLEN_MAX

/-- Every IPv6 address but those of `NtoaReadsPastAddress` round-trips
through a buffer of `IP6ADDR_STRLEN_MAX`. -/
def ip6RoundTrip : ProgramSpec where
  pre state := RegionsPre state IP6_ADDR_CELLS IP6ADDR_STRLEN_MAX ∧
    ¬ NtoaReadsPastAddress (region state (state.vars "rt_addr") IP6_ADDR_CELLS)
  post state final := RoundTripPost state final IP6_ADDR_CELLS IP6ADDR_STRLEN_MAX

end LHL.Bench.Clib.Lwip.TCB
end
