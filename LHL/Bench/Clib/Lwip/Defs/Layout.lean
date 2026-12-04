-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code

/- Configuration:
`LWIP_IPV4 1` and `LWIP_IPV6 1`, so `ip6addr_aton` reads an embedded IPv4
address and `ip6addr_ntoa_r` prints IPv4-mapped addresses as `::FFFF:a.b.c.d`;
`LWIP_IPV6_SCOPES 0`, so there are no IPv6 zones: `ip6_addr_t` is the plain
`{ u32_t addr[4]; }`, `ip6_addr_clear_zone` is empty and `ip6addr_aton` has no
`%zone` suffix (no `netif_find`); `LWIP_NO_CTYPE_H 1`, so the character
classes are the macros of lwip/arch.h:219-224, not `<ctype.h>`;
`LWIP_NOASSERT`, so `LWIP_ASSERT` is empty; `BYTE_ORDER` is the default
`LITTLE_ENDIAN` (lwip/arch.h:66-67), so `lwip_htonl` is the byte swap of
def.c:89-93 and an `u32_t` holds its bytes least significant first.

Memory is the one array `mem` of `LHL/Bench/Clib/Memory.lean`: a pointer is
a cell offset, cell zero is null, and every scalar or array element of the C
objects is one cell. An `u32_t` cell holds a 32-bit pattern, a `char` cell a
byte pattern `0..255`.
-/

namespace LHL.Bench.Clib.Lwip

open LHL LHL.Bench.Clib
/-! ## Constants -/

/-- `IP4ADDR_STRLEN_MAX` (ip4_addr.h:208): `"255.255.255.255"` and its NUL. -/
def IP4ADDR_STRLEN_MAX : Int := 16

/-- `IP6ADDR_STRLEN_MAX` (ip6_addr.h:357). -/
def IP6ADDR_STRLEN_MAX : Int := 46

/-- `PP_HTONL(0x0000FFFFUL)` (def.h:110-113), the third word of an
IPv4-mapped address in `ip6_addr_isipv4mappedipv6` (ip6_addr.h:225). -/
def IP4_MAPPED_WORD2 : Int := 0xFFFF0000

/-! ## Objects

`ip4_addr_t` (ip4_addr.h:51-57) is one cell, its `u32_t addr`; `ip6_addr_t`
(ip6_addr.h:59-67, no `zone` field without scopes) is four cells, `addr[0]` to
`addr[3]` at offsets 0 to 3. Both hold the address in network byte order: on
this little-endian host the first byte of the address is the low byte of the
first word. -/

def IP4_ADDR_CELLS : Int := 1
def IP6_ADDR_CELLS : Int := 4

/-! ## The string literal

`memcpy(buf, IP4MAPPED_HEADER, sizeof(IP4MAPPED_HEADER))` (ip6_addr.c:251)
copies from the static literal `"::FFFF:"`, which lives at a fixed address of
the memory image, as zlib's static tables do (`Zlib/Code/StaticMemory.lean`). -/

namespace StaticMemory

/-- `"::FFFF:"` and its NUL. -/
def ip4MappedHeader : List Int := [58, 58, 70, 70, 70, 70, 58, 0]

def ip4MappedHeaderAddr : Int := 1

/-- The first cell after the static data. -/
def firstFree : Int := ip4MappedHeaderAddr + ip4MappedHeader.length

/-- The null cell, then the literal. -/
def image : List Int := [0] ++ ip4MappedHeader

end StaticMemory

/-! ## Character classes (lwip/arch.h:219-224)

Macros on a `char`. A `char` cell holds the byte pattern `0..255`; the C
`char` is signed, but every comparison of a `char` in these functions is with
a constant below 128, where the signed and unsigned readings agree, and the
classes cast to `u8_t` first, as below. -/

end LHL.Bench.Clib.Lwip
