-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code

/-
Constants of libsodium's codecs, the configuration of the transcription, and
the constant-time comparison macros.

Sources: Configuration, the one the differential test compiles (`sodium/difftest.py`):

  * LP64: `size_t` is 64 bits (`BV 64`), `int` and `unsigned int` 32 bits,
    `char` a signed 8-bit type (x86-64);
  * no `config.h`: `ACQUIRE_FENCE` (private/common.h:292-298) is `(void) 0`,
    and the build warnings of private/common.h:4-17 are silenced with
    `DEV_MODE` and `CONFIGURED`, which change nothing else;
  * assertions enabled (no `NDEBUG`): the `assert` of `sodium_bin2base64` is a
    fault when it fails, so the claim also holds with `NDEBUG`;
  * `sodium_misuse()` (core.c: calls the handler, then `abort()`) is a fault,
    `FAIL`.

Data representation, as in `Zlib/` and `Heatshrink/`: pointers are integer
cell offsets into `mem`, cell zero is the null pointer, and one byte is one
cell holding its 8-bit pattern `0..255`, whatever its C type (`char` or
`unsigned char`). Unsigned values are kept normalized by the `BV` operations
of their C width; a pointer stored in memory (`*hex_end`, `*b64_end`) is the
integer offset itself. The `int` results `0` and `-1` of the decoders are the
integers themselves, as heatshrink's result codes are, and are only compared
for equality.
-/

namespace LHL.Bench.Clib.Sodium

open LHL LHL.Bench.Clib
/-! ## Variants (utils.h:70-73) and masks (codecs.c:162-163) -/

def VARIANT_ORIGINAL : Int := 1
def VARIANT_ORIGINAL_NO_PADDING : Int := 3
def VARIANT_URLSAFE : Int := 5
def VARIANT_URLSAFE_NO_PADDING : Int := 7

/-! ## Platform constants -/

/-- `SIZE_MAX` of LP64. -/
def SIZE_MAX : Int := 18446744073709551615

/-! ## Constant-time comparisons (codecs.c:104-115)

Macros over `unsigned int`, expanded in place as the preprocessor does; each
yields `0x00` for false and `0xFF` for true. -/

end LHL.Bench.Clib.Sodium
