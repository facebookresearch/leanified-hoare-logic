/-
  SPDX-License-Identifier: BSD-3-Clause

  lwIP (d08f477): IPv4 and IPv6 address text conversions.

  The transcribed C functions as LHL procedures, and the drivers of the
  library's claim as LHL programs.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  Configuration: `LWIP_IPV4 1` and `LWIP_IPV6 1` (`ip6addr_aton` reads an
  embedded IPv4 address, `ip6addr_ntoa_r` prints IPv4-mapped addresses as
  `::FFFF:a.b.c.d`), `LWIP_IPV6_SCOPES 0` (no zones: `ip6_addr_t` is
  `{ u32_t addr[4]; }`), `LWIP_NO_CTYPE_H 1` (the character classes are
  lwip/arch.h's macros), `LWIP_NOASSERT`, little-endian.

  Memory is the array `mem`: a pointer is a cell offset, cell zero is
  null, every scalar or array element of a C object is one cell; an
  `u32_t` cell holds a 32-bit pattern, a `char` cell a byte `0..255`.
  `u32_t` arithmetic is 32-bit, `u8_t` 8-bit; `int` counters that stay
  below 2^16 use unbounded `+`.  Address-taken locals (`parts[4]` of
  `ip4addr_aton`, `s_addr` and `inv[3]` of `ip4addr_ntoa_r`, `ip4` of
  `ip6addr_aton`, `addr4` of `ip6addr_ntoa_r`) are arena cells allocated
  at their declaration and released on every return by restoring
  `heap_top`; an exhausted arena is a fault, as a stack overflow would be.
  `for (;;)` loops are `WHILE` on a flag cleared by their `break`s;
  `switch` is an `IF` chain.  The static literal `"::FFFF:"` lives at
  cells 1 to 8 of `mem` (cell 0 is null).
-/
import LHL.Core
import LHL.Notation
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Lwip

def ip6addr_atonBody : Cmd :=
  "check_ipv4_mapped" ::= 0 ;;
  ("zero_blocks" ::= BV.lit 32 8 ;;
   "s" ::= V "cp" ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? A "mem" (V "s") !=? 0) (
     IF (A "mem" (V "s") ==? 58) (
       "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1) (
       IF (A "mem" (V "s") ==? 46) (
         IF (V "zero_blocks" ==? 5 ||? V "zero_blocks" ==? 2) (
           "check_ipv4_mapped" ::= 1 ;;
           "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1) (
           RETURN 0) ;;
         "go" ::= 0) (
         WHEN (!? (BV.cast 8 (A "mem" (V "s")) >=? 48 &&? BV.cast 8 (A "mem" (V "s")) <=? 57 ||? BV.cast 8 (A "mem" (V "s")) >=? 97 &&? BV.cast 8 (A "mem" (V "s")) <=? 102 ||? BV.cast 8 (A "mem" (V "s")) >=? 65 &&? BV.cast 8 (A "mem" (V "s")) <=? 70)) (
           "go" ::= 0))) ;;
     WHEN (V "go" ==? 1) ("s" ::= V "s" + 1))) ;;
  "addr_index" ::= BV.lit 32 0 ;;
  "current_block_index" ::= BV.lit 32 0 ;;
  "current_block_value" ::= BV.lit 32 0 ;;
  "s" ::= V "cp" ;;
  "brk" ::= 0 ;;
  "jumped" ::= 0 ;;
  WHILE (V "brk" ==? 0 &&? A "mem" (V "s") !=? 0) (
    IF (A "mem" (V "s") ==? 58) (
      WHEN (V "addr" !=? 0) (
        IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
          "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.bor 32 (A "mem" (V "addr" + V "addr_index")) (V "current_block_value") ;;
          "addr_index" ::= BV.add 32 (V "addr_index") 1) (
          "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.shl 32 (V "current_block_value") 16)) ;;
      "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
      WHEN (V "check_ipv4_mapped" !=? 0) (
        WHEN (V "current_block_index" ==? 6) (
          "mark" ::= G "heap_top" ;;
          "ip4" ::= CALL "arena_alloc" [1] ;;
          WHEN (V "ip4" <? 0) FAIL ;;
          "ret" ::= CALL "ip4addr_aton" [V "s" + 1, V "ip4"] ;;
          WHEN (V "ret" !=? 0) (
            IF (V "addr" !=? 0) (
              "h" ::= CALL "lwip_htonl" [A "mem" (V "ip4")] ;;
              "mem"⟦V "addr" + 3⟧ ::= V "h" ;;
              "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
              "jumped" ::= 1 ;;
              "brk" ::= 1) (
              G "heap_top" ::= V "mark" ;;
              RETURN 1)) ;;
          G "heap_top" ::= V "mark")) ;;
      WHEN (V "brk" ==? 0) (
        "current_block_value" ::= BV.lit 32 0 ;;
        WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0) ;;
        WHEN (A "mem" (V "s" + 1) ==? 58) (
          WHEN (A "mem" (V "s" + 2) ==? 58) (RETURN 0) ;;
          "s" ::= V "s" + 1 ;;
          WHILE (BV.ult 32 0 (V "zero_blocks")) (
            "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1 ;;
            IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
              "addr_index" ::= BV.add 32 (V "addr_index") 1) (
              WHEN (V "addr" !=? 0) ("mem"⟦V "addr" + V "addr_index"⟧ ::= 0)) ;;
            "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
            WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0))))) (
      IF (BV.cast 8 (A "mem" (V "s")) >=? 48 &&? BV.cast 8 (A "mem" (V "s")) <=? 57 ||? BV.cast 8 (A "mem" (V "s")) >=? 97 &&? BV.cast 8 (A "mem" (V "s")) <=? 102 ||? BV.cast 8 (A "mem" (V "s")) >=? 65 &&? BV.cast 8 (A "mem" (V "s")) <=? 70) (
        IF (BV.cast 8 (A "mem" (V "s")) >=? 48 &&? BV.cast 8 (A "mem" (V "s")) <=? 57) (
          "digit" ::= BV.cast 32 (A "mem" (V "s") - 48)) (
          IF (BV.cast 8 (A "mem" (V "s")) >=? 97 &&? BV.cast 8 (A "mem" (V "s")) <=? 122) (
            "digit" ::= BV.cast 32 (10 + (A "mem" (V "s") - 97))) (
            "digit" ::= BV.cast 32 (10 + (A "mem" (V "s") - 65)))) ;;
        "current_block_value" ::= BV.add 32 (BV.shl 32 (V "current_block_value") 4) (V "digit")) (
        "brk" ::= 1)) ;;
    WHEN (V "brk" ==? 0) ("s" ::= V "s" + 1)) ;;
  WHEN (V "addr" !=? 0) (
    WHEN (V "jumped" ==? 0) (
      IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
        "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.bor 32 (A "mem" (V "addr" + V "addr_index")) (V "current_block_value") ;;
        "addr_index" ::= BV.add 32 (V "addr_index") 1) (
        "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.shl 32 (V "current_block_value") 16)) ;;
    "addr_index" ::= BV.lit 32 0 ;;
    WHILE (BV.ult 32 (V "addr_index") 4) (
      "h" ::= CALL "lwip_htonl" [A "mem" (V "addr" + V "addr_index")] ;;
      "mem"⟦V "addr" + V "addr_index"⟧ ::= V "h" ;;
      "addr_index" ::= BV.add 32 (V "addr_index") 1)) ;;
  WHEN (V "current_block_index" !=? 7) (RETURN 0) ;;
  RETURN 1

/-- ip6_addr.c:71-207. Returns 1 if `cp` could be converted to `addr`, 0 on failure. -/
def ip6addr_aton : Proc :=
  proc ["cp", "addr"] ["addr_index", "zero_blocks", "current_block_index", "current_block_value", "s", "check_ipv4_mapped", "go", "brk", "jumped", "mark", "ip4", "ret", "h", "digit"] ip6addr_atonBody

def ip6addr_ntoa_rBody : Cmd :=
  WHEN (A "mem" (V "addr" + 0) ==? 0 &&? A "mem" (V "addr" + 1) ==? 0 &&? A "mem" (V "addr" + 2) ==? 4294901760) (
    "mark" ::= G "heap_top" ;;
    "addr4" ::= CALL "arena_alloc" [1] ;;
    WHEN (V "addr4" <? 0) FAIL ;;
    "buf_ip4" ::= V "buf" + (8 - 1) ;;
    "buflen_ip4" ::= BV.cast 32 (BV.add 64 (BV.sub 64 (BV.cast 64 (V "buflen")) 8) 1) ;;
    WHEN (BV.slt 32 (V "buflen") 8) (
      G "heap_top" ::= V "mark" ;;
      RETURN 0) ;;
    CALL "memcpy" [V "buf", 1, 8] ;;
    "mem"⟦V "addr4"⟧ ::= A "mem" (V "addr" + 3) ;;
    "ret" ::= CALL "ip4addr_ntoa_r" [V "addr4", V "buf_ip4", V "buflen_ip4"] ;;
    WHEN (V "ret" !=? V "buf_ip4") (
      G "heap_top" ::= V "mark" ;;
      RETURN 0) ;;
    G "heap_top" ::= V "mark" ;;
    RETURN (V "buf")) ;;
  "i" ::= 0 ;;
  "empty_block_flag" ::= BV.lit 8 0 ;;
  "current_block_index" ::= BV.lit 32 0 ;;
  "brk" ::= 0 ;;
  WHILE (BV.ult 32 (V "current_block_index") 8 &&? V "brk" ==? 0) (
    "current_block_value" ::= CALL "lwip_htonl" [A "mem" (V "addr" + BV.lshr 32 (V "current_block_index") 1)] ;;
    WHEN (BV.band 32 (V "current_block_index") 1 ==? 0) (
      "current_block_value" ::= BV.lshr 32 (V "current_block_value") 16) ;;
    "current_block_value" ::= BV.band 32 (V "current_block_value") 65535 ;;
    "cont" ::= 0 ;;
    IF (V "current_block_value" ==? 0) (
      IF (V "current_block_index" ==? 7 &&? V "empty_block_flag" ==? 1) (
        ("mem"⟦V "buf" + V "i"⟧ ::= 58 ;;
         "i" ::= V "i" + 1 ;;
         WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
        "brk" ::= 1) (
        IF (V "empty_block_flag" ==? 0) (
          "next_block_value" ::= CALL "lwip_htonl" [A "mem" (V "addr" + BV.lshr 32 (BV.add 32 (V "current_block_index") 1) 1)] ;;
          WHEN (BV.band 32 (V "current_block_index") 1 ==? 1) (
            "next_block_value" ::= BV.lshr 32 (V "next_block_value") 16) ;;
          "next_block_value" ::= BV.band 32 (V "next_block_value") 65535 ;;
          WHEN (V "next_block_value" ==? 0) (
            "empty_block_flag" ::= BV.lit 8 1 ;;
            ("mem"⟦V "buf" + V "i"⟧ ::= 58 ;;
             "i" ::= V "i" + 1 ;;
             WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
            "cont" ::= 1)) (
          WHEN (V "empty_block_flag" ==? 1) ("cont" ::= 1)))) (
      WHEN (V "empty_block_flag" ==? 1) ("empty_block_flag" ::= BV.lit 8 2)) ;;
    WHEN (V "brk" ==? 0 &&? V "cont" ==? 0) (
      WHEN (BV.ult 32 0 (V "current_block_index")) (
        "mem"⟦V "buf" + V "i"⟧ ::= 58 ;;
        "i" ::= V "i" + 1 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
      IF (BV.band 32 (V "current_block_value") 61440 ==? 0) (
        "zero_flag" ::= BV.lit 8 1) (
        (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12) 10) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12))) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12)) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
      IF (BV.band 32 (V "current_block_value") 3840 ==? 0 &&? V "zero_flag" !=? 0) (
        SKIP) (
        (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8) 10) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8))) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8)) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
      IF (BV.band 32 (V "current_block_value") 240 ==? 0 &&? V "zero_flag" !=? 0) (
        SKIP) (
        (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4) 10) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4))) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4)) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
      (IF (BV.ult 32 (BV.band 32 (V "current_block_value") 15) 10) (
         "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.band 32 (V "current_block_value") 15))) (
         "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.band 32 (V "current_block_value") 15)) 10)) ;;
       "i" ::= V "i" + 1) ;;
      WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
    WHEN (V "brk" ==? 0) ("current_block_index" ::= BV.add 32 (V "current_block_index") 1)) ;;
  "mem"⟦V "buf" + V "i"⟧ ::= 0 ;;
  RETURN (V "buf")

/-- ip6_addr.c:233-353. Writes the text of `*addr` and its NUL into `buf` and returns `buf`, or returns NULL (0) when `buflen` characters do not suffice. -/
def ip6addr_ntoa_r : Proc :=
  proc ["addr", "buf", "buflen"] ["current_block_index", "current_block_value", "next_block_value", "i", "zero_flag", "empty_block_flag", "mark", "addr4", "buf_ip4", "buflen_ip4", "ret", "brk", "cont"] ip6addr_ntoa_rBody

def ip4addr_atonBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "parts" ::= CALL "arena_alloc" [4] ;;
  WHEN (V "parts" <? 0) FAIL ;;
  "pp" ::= V "parts" ;;
  "c" ::= A "mem" (V "cp") ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    WHEN (!? (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57)) (
      G "heap_top" ::= V "mark" ;;
      RETURN 0) ;;
    "val" ::= BV.lit 32 0 ;;
    "base" ::= BV.lit 8 10 ;;
    WHEN (V "c" ==? 48) (
      ("cp" ::= V "cp" + 1 ;;
       "c" ::= A "mem" (V "cp")) ;;
      IF (V "c" ==? 120 ||? V "c" ==? 88) (
        "base" ::= BV.lit 8 16 ;;
        "cp" ::= V "cp" + 1 ;;
        "c" ::= A "mem" (V "cp")) (
        "base" ::= BV.lit 8 8)) ;;
    ("go2" ::= 1 ;;
     WHILE (V "go2" ==? 1) (
       IF (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57) (
         IF (V "base" ==? 8 &&? BV.ule 32 8 (BV.cast 32 (V "c" - 48))) (
           "go2" ::= 0) (
           "val" ::= BV.add 32 (BV.mul 32 (V "val") (V "base")) (BV.cast 32 (V "c" - 48)) ;;
           "cp" ::= V "cp" + 1 ;;
           "c" ::= A "mem" (V "cp"))) (
         IF (V "base" ==? 16 &&? (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57 ||? BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 102 ||? BV.cast 8 (V "c") >=? 65 &&? BV.cast 8 (V "c") <=? 70)) (
           IF (BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 122) (
             "t" ::= 97) (
             "t" ::= 65) ;;
           "val" ::= BV.bor 32 (BV.shl 32 (V "val") 4) (BV.cast 32 (V "c" + 10 - V "t")) ;;
           "cp" ::= V "cp" + 1 ;;
           "c" ::= A "mem" (V "cp")) (
           "go2" ::= 0)))) ;;
    IF (V "c" ==? 46) (
      WHEN (V "parts" + 3 <=? V "pp") (
        G "heap_top" ::= V "mark" ;;
        RETURN 0) ;;
      "mem"⟦V "pp"⟧ ::= V "val" ;;
      "pp" ::= V "pp" + 1 ;;
      "cp" ::= V "cp" + 1 ;;
      "c" ::= A "mem" (V "cp")) (
      "go" ::= 0)) ;;
  WHEN (V "c" !=? 0 &&? !? (V "c" ==? 32 ||? V "c" ==? 12 ||? V "c" ==? 10 ||? V "c" ==? 13 ||? V "c" ==? 9 ||? V "c" ==? 11)) (
    G "heap_top" ::= V "mark" ;;
    RETURN 0) ;;
  ("k" ::= V "pp" - V "parts" + 1 ;;
   IF (V "k" ==? 0) (
     G "heap_top" ::= V "mark" ;;
     RETURN 0) (
     IF (V "k" ==? 1) (
       SKIP) (
       IF (V "k" ==? 2) (
         WHEN (BV.ult 32 16777215 (V "val")) (
           G "heap_top" ::= V "mark" ;;
           RETURN 0) ;;
         WHEN (BV.ult 32 255 (A "mem" (V "parts"))) (
           G "heap_top" ::= V "mark" ;;
           RETURN 0) ;;
         "val" ::= BV.bor 32 (V "val") (BV.shl 32 (A "mem" (V "parts")) 24)) (
         IF (V "k" ==? 3) (
           WHEN (BV.ult 32 65535 (V "val")) (
             G "heap_top" ::= V "mark" ;;
             RETURN 0) ;;
           WHEN (BV.ult 32 255 (A "mem" (V "parts")) ||? BV.ult 32 255 (A "mem" (V "parts" + 1))) (
             G "heap_top" ::= V "mark" ;;
             RETURN 0) ;;
           "val" ::= BV.bor 32 (V "val") (BV.bor 32 (BV.shl 32 (A "mem" (V "parts")) 24) (BV.shl 32 (A "mem" (V "parts" + 1)) 16))) (
           WHEN (V "k" ==? 4) (
             WHEN (BV.ult 32 255 (V "val")) (
               G "heap_top" ::= V "mark" ;;
               RETURN 0) ;;
             WHEN (BV.ult 32 255 (A "mem" (V "parts")) ||? BV.ult 32 255 (A "mem" (V "parts" + 1)) ||? BV.ult 32 255 (A "mem" (V "parts" + 2))) (
               G "heap_top" ::= V "mark" ;;
               RETURN 0) ;;
             "val" ::= BV.bor 32 (V "val") (BV.bor 32 (BV.bor 32 (BV.shl 32 (A "mem" (V "parts")) 24) (BV.shl 32 (A "mem" (V "parts" + 1)) 16)) (BV.shl 32 (A "mem" (V "parts" + 2)) 8)))))))) ;;
  WHEN (V "addr" !=? 0) (
    "h" ::= CALL "lwip_htonl" [V "val"] ;;
    "mem"⟦V "addr"⟧ ::= V "h") ;;
  G "heap_top" ::= V "mark" ;;
  RETURN 1

/-- ip4_addr.c:144-258. Returns 1 if `cp` could be converted to `addr`, 0 on failure; writes `*addr` (when not null) only on success. -/
def ip4addr_aton : Proc :=
  proc ["cp", "addr"] ["mark", "val", "base", "c", "parts", "pp", "go", "go2", "t", "k", "h"] ip4addr_atonBody

def ip4addr_ntoa_rBody : Cmd :=
  "mark" ::= G "heap_top" ;;
  "s_addr" ::= CALL "arena_alloc" [4] ;;
  WHEN (V "s_addr" <? 0) FAIL ;;
  "inv" ::= CALL "arena_alloc" [3] ;;
  WHEN (V "inv" <? 0) FAIL ;;
  "len" ::= 0 ;;
  "word" ::= A "mem" (V "addr") ;;
  "mem"⟦V "s_addr"⟧ ::= BV.cast 8 (V "word") ;;
  "mem"⟦V "s_addr" + 1⟧ ::= BV.cast 8 (BV.lshr 32 (V "word") 8) ;;
  "mem"⟦V "s_addr" + 2⟧ ::= BV.cast 8 (BV.lshr 32 (V "word") 16) ;;
  "mem"⟦V "s_addr" + 3⟧ ::= BV.cast 8 (BV.lshr 32 (V "word") 24) ;;
  "rp" ::= V "buf" ;;
  "ap" ::= V "s_addr" ;;
  "n" ::= BV.lit 8 0 ;;
  WHILE (BV.ult 8 (V "n") 4) (
    "i" ::= BV.lit 8 0 ;;
    "more" ::= 1 ;;
    WHILE (V "more" !=? 0) (
      "rem" ::= BV.urem 8 (A "mem" (V "ap")) 10 ;;
      "mem"⟦V "ap"⟧ ::= BV.udiv 8 (A "mem" (V "ap")) 10 ;;
      "mem"⟦V "inv" + V "i"⟧ ::= BV.cast 8 (48 + V "rem") ;;
      "i" ::= BV.add 8 (V "i") 1 ;;
      "more" ::= A "mem" (V "ap")) ;;
    ("i_old" ::= V "i" ;;
     "i" ::= BV.sub 8 (V "i") 1) ;;
    WHILE (V "i_old" !=? 0) (
      ("len_old" ::= V "len" ;;
       "len" ::= V "len" + 1 ;;
       WHEN (BV.sle 32 (V "buflen") (V "len_old")) (
         G "heap_top" ::= V "mark" ;;
         RETURN 0)) ;;
      "mem"⟦V "rp"⟧ ::= A "mem" (V "inv" + V "i") ;;
      "rp" ::= V "rp" + 1 ;;
      "i_old" ::= V "i" ;;
      "i" ::= BV.sub 8 (V "i") 1) ;;
    ("len_old" ::= V "len" ;;
     "len" ::= V "len" + 1 ;;
     WHEN (BV.sle 32 (V "buflen") (V "len_old")) (
       G "heap_top" ::= V "mark" ;;
       RETURN 0)) ;;
    "mem"⟦V "rp"⟧ ::= 46 ;;
    "rp" ::= V "rp" + 1 ;;
    "ap" ::= V "ap" + 1 ;;
    "n" ::= BV.add 8 (V "n") 1) ;;
  "rp" ::= V "rp" - 1 ;;
  "mem"⟦V "rp"⟧ ::= 0 ;;
  G "heap_top" ::= V "mark" ;;
  RETURN (V "buf")

/-- ip4_addr.c:284-321. Writes the dotted decimal text of `*addr` and its NUL into `buf` and returns `buf`, or returns NULL (0) once `buflen` characters do not suffice. -/
def ip4addr_ntoa_r : Proc :=
  proc ["addr", "buf", "buflen"] ["mark", "s_addr", "inv", "rp", "ap", "rem", "n", "i", "len", "word", "more", "i_old", "len_old"] ip4addr_ntoa_rBody

def lwip_htonlBody : Cmd :=
  RETURN (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "n") 255) 24) (BV.shl 32 (BV.band 32 (V "n") 65280) 8)) (BV.lshr 32 (BV.band 32 (V "n") 16711680) 8)) (BV.lshr 32 (BV.band 32 (V "n") 4278190080) 24))

/-- def.c:89-93. `return PP_HTONL(n);`: the four bytes of `n` reversed. -/
def lwip_htonl : Proc :=
  proc ["n"] [] lwip_htonlBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("ip6addr_aton", ip6addr_aton),
  ("ip6addr_ntoa_r", ip6addr_ntoa_r),
  ("ip4addr_aton", ip4addr_aton),
  ("ip4addr_ntoa_r", ip4addr_ntoa_r),
  ("lwip_htonl", lwip_htonl),
  ("arena_reset", Memory.arena_reset),
  ("arena_alloc", Memory.arena_alloc),
  ("memset", Memory.memset),
  ("memcpy", Memory.memcpy),
  ("memmove", Memory.memmove),
  ("cellcpy", Memory.cellcpy),
  ("malloc", Memory.malloc),
  ("free", Memory.free),
  ("realloc_sized", Memory.realloc_sized)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap", "heap_top", "rt_arena_base", "rt_addr", "rt_buf", "rt_back", "rt_ret", "rt_res"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

def ip4ProgramMain : Cmd :=
  CALL "arena_reset" [G "rt_arena_base"] ;;
  G "rt_res" ::= 0 ;;
  ("rv" ::= CALL "ip4addr_ntoa_r" [G "rt_addr", G "rt_buf", 16] ;;
   G "rt_ret" ::= V "rv") ;;
  WHEN (G "rt_ret" ==? G "rt_buf") (
    "rv" ::= CALL "ip4addr_aton" [G "rt_buf", G "rt_back"] ;;
    G "rt_res" ::= V "rv")

def ip4Program : Program where
  ints := ints
  arrays := arrays
  procs := ("main", proc [] ["rv"] ip4ProgramMain) :: procs
  main := "main"

def ip6ProgramMain : Cmd :=
  CALL "arena_reset" [G "rt_arena_base"] ;;
  G "rt_res" ::= 0 ;;
  ("rv" ::= CALL "ip6addr_ntoa_r" [G "rt_addr", G "rt_buf", 46] ;;
   G "rt_ret" ::= V "rv") ;;
  WHEN (G "rt_ret" ==? G "rt_buf") (
    "rv" ::= CALL "ip6addr_aton" [G "rt_buf", G "rt_back"] ;;
    G "rt_res" ::= V "rv")

def ip6Program : Program where
  ints := ints
  arrays := arrays
  procs := ("main", proc [] ["rv"] ip6ProgramMain) :: procs
  main := "main"

end LHL.Bench.Clib.Lwip
