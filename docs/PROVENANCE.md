# Provenance of third-party sources

Every benchmark program transcribed from third-party code, with its upstream
(URL and commit or version) and licence. One section per family. Copyright
notices of what ships are in `NOTICE`, licence texts in `LICENSE` and
`LICENSES/`.

## svd (SV-COMP, 100 programs, `LHL/Bench/Svd/`)

**Upstream.** [sv-benchmarks](https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks),
commit `07b00127ac57f773f9de6eee95821b6947948dbe`. Each program is a C
verification task (`c/<dir>/<task>.yml` and the C file it names) with the
property `unreach-call.prp`, translated to LHL.
The LHL modules carry no C text and no C comment: they are a translation
(a derived work) of the C programs.

**Licence filter.** Only programs under a permissive licence ship
(Apache-2.0, BSD-2-Clause, BSD-3-Clause, MIT). Programs under copyleft
licences (GPL-2.0, GPL-3.0-or-later) or without a clear licence
(`LicenseRef-unknown`) are excluded.

**Selection.** 100 programs ship across seven SV-COMP categories (Loops 23,
Arrays 23, Recursive 19, ControlFlow 13, BitVectors 11, ECA 6, XCSP 5),
excluding programs whose translation loses C integer semantics. Every
shipped program's expected verdict matches its upstream `.yml` verdict.

**Attribution.** Each program module's header carries the
`SPDX-License-Identifier` of its source (the `Wf` siblings, which contain
no upstream material, carry Apache-2.0). The `svd` section of `NOTICE`
lists, per sv-benchmarks directory, the number of programs, the licence and
where it was read, and the upstream copyright lines (the C files'
`SPDX-FileCopyrightText`, else the directory licence file's `Copyright`
lines; `.reuse/dep5` records `Copyright: unknown` for the Apache-2.0
directories that have neither). Licence texts: `LICENSE` (Apache-2.0) and
`LICENSES/{BSD-2-Clause,BSD-3-Clause,MIT}.txt` (the REUSE texts of
sv-benchmarks' `LICENSES/`).

The table below groups the shipped programs by sv-benchmarks directory (the
individual task paths are omitted here because sv-benchmarks file names
encode verdicts).

| sv-benchmarks directory | programs | licence | read from |
|---|---:|---|---|
| `c/array-cav19` | 2 | Apache-2.0 | `LICENSE` |
| `c/array-examples` | 10 | Apache-2.0 | `LICENSE.txt` |
| `c/array-industry-pattern` | 4 | Apache-2.0 | `License.txt` |
| `c/array-programs` | 7 | Apache-2.0 | `License.txt` |
| `c/bitvector` | 10 | Apache-2.0 | C header |
| `c/bitvector-regression` | 1 | Apache-2.0 | `LICENSE.txt` (Dirk Beyer) |
| `c/eca-rers2012` | 5 | Apache-2.0 | C header |
| `c/eca-rers2018` | 1 | Apache-2.0 | `License.txt` |
| `c/infeasible-control-flow` | 10 | Apache-2.0 | C header |
| `c/loop-acceleration` | 9 | BSD-2-Clause | `LICENSE` (Matt Lewis) |
| `c/loop-crafted` | 3 | Apache-2.0 | `License.txt` |
| `c/loop-invariants` | 1 | Apache-2.0 | C header |
| `c/loop-invgen` | 1 | Apache-2.0 | `LICENSE.txt` |
| `c/loop-lit` | 1 | Apache-2.0 | `LICENSE.txt` |
| `c/loop-new` | 1 | Apache-2.0 | `LICENSE.txt` |
| `c/loop-simple` | 1 | Apache-2.0 | C header |
| `c/loops-crafted-1` | 6 | Apache-2.0 | `License.txt` |
| `c/recursive` | 9 | BSD-2-Clause | `LICENSE.txt` (University of Freiburg) |
| `c/recursive-simple` | 10 | Apache-2.0 | `LICENSE.txt` |
| `c/unsignedintegeroverflow-sas23` | 3 | Apache-2.0 | C header |
| `c/xcsp` | 5 | MIT | C header |

Totals: Apache-2.0 77, BSD-2-Clause 18, MIT 5; 80 programs expected to
hold, 20 to be refuted.

## clib

The clib programs are Lean transcriptions of C functions (one LHL procedure
per C function, `LHL/Bench/Clib/<Lib>/Code.lean`); the C files themselves
are not shipped. Every transcribed file was verified byte-for-byte against
its public upstream repository (recorded by `git hash-object` blob id below).

**Attribution.** Each `LHL/Bench/Clib/<Lib>/Code.lean` (the transcription)
carries, in its header, the `SPDX-License-Identifier` of the files it
transcribes; every other clib module (contracts, `Memory.lean`,
`Common.lean`, `Wf.lean`, aggregators) was written for the benchmark and
carries Apache-2.0. The `clib` section of `NOTICE` lists per library the
tasks, the licence, the upstream and the copyright lines of the transcribed
files (and mynewt's ASF `NOTICE`). The licence texts are in `LICENSES/`
(`BSD-2-Clause`, `BSD-3-Clause`, `MIT`, `ISC`, `Zlib`, `OLDAP-2.8`,
`CC0-1.0`, `0BSD`, `Unlicense`, `LLVM-exception`, and
`LicenseRef-Cygnus-1994` for the 1994 Cygnus Support notice of picolibc's
`memchr.c` and `memcmp.c`, which has no SPDX id).

**Upstream verification.** Every licence is permissive. All 22 hard
libraries were checked byte-for-byte against their public upstream
repositories (every transcribed file's git blob id matched its pinned tag
or commit below), and the six `funcorrect-175` libraries are pinned to
public commits or release archives.

### Migrated

funcorrect-175: the six libraries, pinned to an upstream commit or release
archive, each with its licence file.

| library | upstream | version / commit | licence | licence text | transcribed | status |
|---|---|---|---|---|---|---|
| lwIP | <https://github.com/lwip-tcpip/lwip> | commit `d08f4773edd0182b7910fc8f046eed82ffcd67c9` | BSD-3-Clause | `COPYING` of the tree | `src/core/def.c:89-93` (`lwip_htonl`), `src/core/ipv4/ip4_addr.c:144-258, 284-321` (`ip4addr_aton`, `ip4addr_ntoa_r`), `src/core/ipv6/ip6_addr.c:71-207, 233-353` (`ip6addr_aton`, `ip6addr_ntoa_r`); configuration `lwipopts.h`/`arch/cc.h` written for the benchmark (not upstream) | clear |
| heatshrink | <https://github.com/atomicobject/heatshrink> | 0.4.1, commit `7d419e1fa4830d0b919b9b6a91fe2fb786cf3280` | ISC | `LICENSE` of the tree | `heatshrink_decoder.c`, `heatshrink_encoder.c` in the static configuration (`HEATSHRINK_DYNAMIC_ALLOC` 0, input buffer 32, window 8 bits, lookahead 4 bits, `HEATSHRINK_USE_INDEX` 1; upstream's default is dynamic allocation) | clear |
| LMDB `midl.c` | <https://github.com/LMDB/lmdb> | branch `mdb.master3`, commit `253ba5219172531b719bc14fee6b4aa1a2a5c4a5` | OpenLDAP Public License 2.8 | `LICENSE` of the tree | `libraries/liblmdb/midl.c` (the ID-list functions); the two definitions `midl.h` needs from `lmdb.h` (192-203) | clear |
| libsodium codecs | <https://github.com/jedisct1/libsodium> | commit `60b751cd14418fae2d17e6f1003e43622b3e5a25` | ISC | `LICENSE` of the tree | `src/libsodium/sodium/codecs.c:13-343` (hex and base64) | clear |
| tinf | <https://github.com/jibsen/tinf> | 1.2.1, commit `57ffa1f1d5e3dde19011b2127bd26d01689b694b` | Zlib | `LICENSE` of the tree (the same terms as each file's header) | `src/tinflate.c`, `src/tinfzlib.c`, `src/adler32.c` | clear |
| zlib | <https://zlib.net>; archive `https://deb.debian.org/debian/pool/main/z/zlib/zlib_1.3.dfsg+really1.3.1.orig.tar.gz`, SHA-256 `60dd315c07f616887caa029408308a018ace66e3d142726a97db164b3b8f69fb` | 1.3.1 (`ZLIB_VERSION "1.3.1"`) | Zlib | `LICENSE` of the tree | `adler32.c`, `compress.c`, `deflate.c`, `inflate.c`, `inftrees.c`, `trees.c`, `uncompr.c`, `zutil.c` (the functions of the compress/uncompress round trip) | clear |
| C library procedures (`Memory.lean`) | none: written for the benchmark (arena, `memset`, `memcpy`, `memmove`, `cellcpy`, `malloc`, `free`, `realloc_sized`, `arena_reset` in the cell model) | | Apache-2.0 (this repository) | | | clear |

The contracts (`LHL/Bench/Clib/<Lib>/{TCB,IntermediateSpecs,Defs}`) are
written for the benchmark (Apache-2.0); their docstrings refer to upstream
files by name and line numbers.

### Hard libraries (verified against upstream)

The 22 hard libraries (76 tasks; `LHL/Bench/Clib/<Lib>/`, one LHL
procedure per transcribed C function, contracts over the shared vocabulary
`LHL/Bench/Clib/Hard/Memory.lean`). Each transcribed file is identified by
its `git hash-object` blob id (below) and verified byte-identical to its
public repository at the pinned tag or commit. The licence column was read
upstream at the pin: the repository's licence file and the transcribed
files' headers.

| library | upstream | pinned at | licence | read from (upstream, at the pin) |
|---|---|---|---|---|
| bitarray | <https://github.com/noporpoise/BitArray> | commit `21ae09d8d5086ec06a3f86f1965c9ad7cfef21f1` | CC0-1.0 | `LICENSE` (CC0 1.0); headers "Public Domain" |
| contiki | <https://github.com/contiki-os/contiki> | commit `32b5b17f674232867c22916bb2e2534c8e9a92ff` | BSD-3-Clause | `LICENSE`; header of `uip.c` |
| dwarf (elftoolchain libdwarf) | <https://github.com/freebsd/freebsd-src> `contrib/elftoolchain` | `main` at `3d35051f2901802ff8c3385b262ac541ba670a9c` | BSD-2-Clause | header of `libdwarf_rw.c` |
| freebsd (libc, compiler-rt) | <https://github.com/freebsd/freebsd-src> (compiler-rt: its `contrib/llvm-project` copy) | `main` at `3d35051f2901802ff8c3385b262ac541ba670a9c` | per file: BSD-2/3-Clause, ISC, MIT; compiler-rt Apache-2.0 WITH LLVM-exception | file headers (compiler-rt: SPDX lines) |
| gauthpam | <https://github.com/google/google-authenticator-libpam> | tag `1.11` | Apache-2.0 | `LICENSE`; headers |
| kent | <https://github.com/ucscGenomeBrowser/kent> | tag `v505_base` | MIT | `src/lib/LICENSE` (MIT, UC Regents); the header of `rle.c` grants all use (Jim Kent) |
| libdivsufsort | <https://github.com/y-256/libdivsufsort> | tag `2.0.1` | MIT | `COPYING`; headers |
| libuv | <https://github.com/libuv/libuv> | tag `v1.53.0` | ISC | header of `idna.c` (the repository's `LICENSE` is MIT) |
| lwjson | <https://github.com/MaJerle/lwjson> | branch `develop` at `98a91d7940d3f6fad2a2e930083285d702cd570a` (two files are newer than `v1.10.1`) | MIT | `LICENSE`; headers |
| mynewt | <https://github.com/apache/mynewt-core> | tag `mynewt_1_15_0_tag` | Apache-2.0 | `LICENSE`, `NOTICE`; headers |
| natsort | <https://github.com/sourcefrog/natsort> | commit `c86e9493bb3a22e38e1b1e37f87e0728158fe867` | Zlib | header of `strnatcmp.c` (no licence file) |
| opus | <https://github.com/xiph/opus> | tag `v1.4` | BSD-2-Clause | headers of `entcode.c`, `mathops.c` (the repository's `COPYING` is BSD-3-Clause); the vendor SDK copy is byte-identical to `v1.4` |
| pdclib | <https://github.com/DevSolar/pdclib> | commit `38b588d2f97ca5346ebebfd01f05f318ef116692` | CC0-1.0 | `COPYING.CC0`; headers "Public Domain" |
| picolibc | <https://github.com/picolibc/picolibc> | `main` at `050c4f6cba6786fde99a2cc1367b658ea4fac89f` (`memchr.c`, `memmem.c` are newer than `1.8.12`) | per file: BSD-3-Clause, MIT (`strverscmp.c`), `LicenseRef-Cygnus-1994` (`memchr.c`, `memcmp.c`) | `COPYING.picolibc`; headers |
| pxfwlib | <https://github.com/piconomix/px-fwlib> | commit `da93b358bf5f2a60e4ade5dd36af62bf91274744` | MIT | `LICENSE.md`; headers |
| readstat | <https://github.com/WizardMac/ReadStat> (as vendored by pyreadstat 1.3.7) | commit `98813868140c835fd56ce61de5894c3359b15c5e` | MIT | `LICENSE` (Evan Miller); header "see LICENSE"; the file's SipHash part (CC0-1.0) is not transcribed |
| rhash | <https://github.com/rhash/RHash> | tag `v1.4.6` | 0BSD | `COPYING` |
| skeetoscratch | <https://github.com/skeeto/scratch> | commit `68ab5f08e25a86c1c46fb2ddf279d2595c191c5b` | Unlicense | `UNLICENSE`; headers |
| sqlean | <https://github.com/nalgeon/sqlean> | `main` at `3db92f8acd1e92ac25244498f29476db8ae08f13` (`base85.c` is newer than `0.28.4`) | MIT | `LICENSE`; header |
| swensonsort | <https://github.com/swenson/sort> | commit `24f5b8b13810ad130109c7b56daf8e99ab0fe1b8` | MIT | `LICENSE.md` (the header of `sort.h` has copyright lines only) |
| toybox | <https://github.com/landley/toybox> | tag `0.8.15` | 0BSD | `LICENSE` (the header of `lib.c` has a copyright line only) |
| wamr | <https://github.com/bytecodealliance/wasm-micro-runtime> | tag `WAMR-2.4.3` | Apache-2.0 WITH LLVM-exception | `LICENSE`; SPDX headers |

**Blob ids.** The files the transcriptions were made from, byte for byte,
with their `git hash-object` ids (licence files included where they were
copied):

| library | files (blob id) |
|---|---|
| bitarray | `LICENSE` `6b188f3996846bc3355dbc1ba4f90b640e8cf296`<br>`bit_array.c` `3a0750c581c7d6566a0352e70df3843f62fda750`<br>`bit_array.h` `3b73a6364454e754351829bdbd6faf3c1fa7ceca`<br>`bit_macros.h` `6cd937d67acdb04457561ab8151a8c739ba4f9f9` |
| contiki | `uip.c` `331cb756225ac44242bb647023e4d39ed094ffdb` |
| dwarf | `libdwarf_rw.c` `f0286d5fa831eb4f06c2cff302cec9ed86df9997` |
| freebsd | `bitstring.h` `8a976962dd364ea0ca0516ee3c98dec0b2f1d038`<br>`clzsi2.c` `d75f56d937b074a7a0a2c3708d8b4e048246e461`<br>`compiler-rt-LICENSE.TXT` `5a79a1b9d5cb0af9a779751f07033e44ca3b14d8`<br>`ctype.h` `2e5827cc02f99463cb181965fc3ddd4bb518655f`<br>`ffs.c` `e0308ef76baeaf1aefd8faeeefe3b51d3241d7d8`<br>`ffsl.c` `c3a87a9025267d032ef110ffd87e9dcaafb93f2e`<br>`getopt_long.c` `99be520fe3329646e495d06e35036ae957a7f13a`<br>`int_div_impl.inc` `dc1f97cbeae537728dc0b9fe119a43d5db122d5e`<br>`int_types.h` `7c7f8cb64aa9a176e888e688abaa5530c16489a1`<br>`memmem.c` `53eb8a9f37835a1e892c4b3b4bdc532aaa0f215e`<br>`spsp.c` `a07dbab016c1a4537a2ed8e8ab46e67492672678`<br>`strcspn.c` `88bf68ff07335d038dc7aa7fbb28c760bb3555ed`<br>`strtoul.c` `8644fcbd3a2720995718c67d06f6a5f101a30c40`<br>`timingsafe_memcmp.c` `97a146e06a2bf42efb29226aae4a8bd0e7ca7b92`<br>`udivsi3.c` `3894e1597552f02da0af12069e3b8d4029feebaa` |
| gauthpam | `LICENSE` `d645695673349e3947e8e5ae42332d0ac3164cd7`<br>`base32.c` `64c572f42b727290972f94cadf8a4cc6ef542a8e`<br>`base32.h` `fb4da0bee5e2322e2598bcc3e2a5cd190c63c817` |
| kent | `LICENSE` `4857cbc83cb9f826df3ecfff7ca79c2bb2cd3c92`<br>`rle.c` `58ff09b8e5f4e2b564867be801a51dd84432f175` |
| libdivsufsort | `trsort.c` `6fe3e67baa4c99ef65b6c40b9be5fae3efda4aa4`<br>`utils.c` `90fb23efa89a2cf5a26091f1541743d9eb331dda` |
| libuv | `idna.c` `db1edafbec3bd4803aee4cfb83d3f3cf51619ba7` |
| lwjson | `lwjson.h` `8f2b48f907cd9b8d4ebdd8f0393d8c9649a76546`<br>`lwjson_opt.h` `f86dc0668629f660aaea877dc1896ad4b7629bb1`<br>`lwjson_utils.c` `d40d1da7fc4a89c0534ec390df7092ab893ebcdb` |
| mynewt | `LICENSE` `48c8d4c2bee7347ae6cdb2ab2e7889d071cdc5fa`<br>`NOTICE` `a58649c07fcac6242d46104efc9389e7d61cfb6e`<br>`base62.c` `503d09022a68cc1720e04a544eb5571997d487fc`<br>`base62.h` `56d661bef9d6005c2299457dd3f4ba3ad02c1ddb`<br>`bit_set.c` `91e10c0bb80ab2682e5d9e096afb543ccb7df4b1` |
| natsort | `strnatcmp.c` `74cbb61a5412eed1692f603563f0d949ce844472`<br>`strnatcmp.h` `51a3c4e8cb6fc2834162477995b3caedd4bd96df` |
| opus | `entcode.c` `70f32016ecee977045d9f05da7c7fa16346d4142`<br>`mathops.c` `6ee9b9e101618724170e38452185638ad7dc8ed4` |
| pdclib | `COPYING.CC0` `0e259d42c996742e9e3cba14c677129b2c1b6311`<br>`_PDCLIB_bigint_from_bigint.c` `2046e8c9e5d7aae450deaba4d38e1a3123acc121`<br>`_PDCLIB_bigint_from_digit.c` `5714aea25816586ff28458733f4683fcff9e3b09`<br>`_PDCLIB_bigint_mul.c` `812cdeff0e830d04bc49c02a8295de12a156763d`<br>`_PDCLIB_bigint_shl.c` `a04e752ce1d1828fba687db8919e984d99d84ce1`<br>`_PDCLIB_digits.c` `c35702a43dab57e3ee9d26e30b876a52c65d6332`<br>`_PDCLIB_internal.h` `1ad3c66099edae6ae2a4b14d0a1cebbda2a177b2`<br>`_PDCLIB_print.h` `015b0ff3d4306bc3890c97f0cad186882b2fa2e1`<br>`_PDCLIB_stdinit.c` `6e9c84a3fe2ebc260d3fded2a4a27e20c06cc28d`<br>`_PDCLIB_strtox_main.c` `cf50e23584139467ac7e39f8c0c24bdc2f138aea`<br>`ldiv.c` `0f51944fac77df4e4111da70617ace732d5354b8`<br>`memchr.c` `5e0186c7825d5142006dcd69845e111d70702a45`<br>`tolower.c` `bb14494afb7c3513970be11f736d97c348e5ae23` |
| picolibc | `COPYING.picolibc` `471fbeba259be46e645be5169674f170a9d438c9`<br>`isdigit.c` `f3184b63d76225c7b781aed81824071ea09a0f36`<br>`memchr.c` `dc2fed51aa5543496eb94e1e315e20e18aaac22c`<br>`memcmp.c` `7e29460f012bf5952b02efba14556897aa95608d`<br>`memmem.c` `8464848d9eacc42e5c34c0897d629395a3b56b78`<br>`strverscmp.c` `c020ea68a891f1f07a4bd4715e864dada333f113`<br>`utoa.c` `833064a69e847499c1e94232fbaed59d83e10b88` |
| pxfwlib | `LICENSE.md` `5ee1b1ffb8062ed5e22d7e30e78bb073bf482e49`<br>`px_ring_buf.c` `9b4c0358f0b5da2d6701eeb8e31f935ec53a7520`<br>`px_ring_buf.h` `a015c3bbcd1e0c6d7623d7211476ae69d8f04015` |
| readstat | `CKHashTable.c` `bf826dc0453229a50966c92c8bf192840a219536`<br>`CKHashTable.h` `337f678be1540a5b27d4344b70fa9939e33fbecd`<br>`LICENSE` `2fec869a2ee9b6348e8bc291255ba0082875d9c2` |
| rhash | `COPYING` `be7d4a9fc73daf2c3d75e10b3817b2fe15f7dc4f`<br>`hex.c` `b0119045e34cea136807bdc2c26d76e5b6f4e839` |
| skeetoscratch | `UNLICENSE` `68a49daad8ff7e35068f2b7a97d643aab440eaec`<br>`rfc1035encode.c` `43964d142c23472811fa38f40d45c1c4bb9690e7`<br>`urldecode.c` `f5e2e32769be1b9010b2fa154edef08ffa7d24bd` |
| sqlean | `LICENSE` `a386b83d0419926ad9e71c50c814751c6643b950`<br>`base85.c` `cb6687194a734248c58b90e2b895a224591d704f` |
| swensonsort | `LICENSE.md` `ef4e974b6c1f3e71424e4350538fe1db5d9801f4`<br>`sort.h` `23164144d537d36a4fa9cf2c4d7c4a2f421258d9` |
| toybox | `LICENSE` `24d959a414acc36030ddac2c832b3443a41fde1a`<br>`lib.c` `1bfed02865a08bfbe9dbad6559dfd40d634dd175` |
| wamr | `LICENSE` `c6bd7e0c590f2f5be25d1e88402601c159c5ef68`<br>`bh_leb128.c` `8e4b13dce8acc6fdab90507e57663742528f0f77`<br>`bh_leb128.h` `ce73b4b88d584fc78b1b530c1dabcaa93db164f8` |

## memsafe (380 programs, 38 libraries, `LHL/Bench/Memsafe/`)

The memsafe programs (`LHL/Bench/Memsafe/`) are LHL translations of C
library functions and of a test harness per task. The LHL modules are what
the benchmark ships; each module's header carries
`SPDX-License-Identifier: Apache-2.0 AND <the library's licence>`, and
`NOTICE` (section memsafe) lists every shipped library with its licence,
repository, release and copyright line.

Every shipped library is under a permissive licence and every translated
library file was verified byte-for-byte against its public upstream release
or commit (38 libraries, 380 tasks; `quickjs` is an excerpt of a pinned
public commit). Libraries whose translated files did not match a public
upstream release or could not be verified via git fetch (13 libraries, 354
tasks: `civetweb`, `libavif`, `libbacktrace`, `libtirpc`, `libzip`, `lzma`,
`micropython`, `nghttp3`, `openssh`, `picohttpparser`, `safestringlib`,
`unbound`, `wdns`), as well as copyleft, non-open-source, locally patched,
or disclosure-sensitive libraries, are excluded.

### Shipped libraries (380 tasks)

| Library | Tasks | Licence (SPDX) | Upstream | Release / commit |
|---|---:|---|---|---|
| boringssl | 18 | `Apache-2.0` | https://github.com/google/boringssl | `603b54d3d338efde4b84ece7be9aa410e44b1417` |
| brotli | 4 | `MIT` | https://github.com/google/brotli | `86ee1f65f62d6272345dee751d49e7d1f01c2b11` |
| bzip2 | 5 | `bzip2-1.0.6` | https://sourceware.org/git/bzip2.git | `bzip2-1.0.6`, `bzip2-1.0.8` |
| capstone | 40 | `BSD-3-Clause AND NCSA` | https://github.com/capstone-engine/capstone | `5.0.7` |
| cares | 2 | `MIT` | https://github.com/c-ares/c-ares | `v1.34.6` |
| cjson | 5 | `MIT` | https://github.com/DaveGamble/cJSON | `v1.7.18`, `v1.7.19` |
| cmp | 8 | `MIT` | https://github.com/camgunz/cmp | `e564b7a06bd39e7ab2f19f9a616a3d268638a88d` |
| curl | 2 | `curl` | https://github.com/curl/curl | `curl-7_65_0`, `curl-8_21_0` |
| flatcc | 5 | `Apache-2.0` | https://github.com/dvidelabs/flatcc | `12bf199565bd260619604bb8a21641446ce4bb36` |
| heatshrink | 6 | `ISC` | https://github.com/atomicobject/heatshrink | `7d419e1fa4830d0b919b9b6a91fe2fb786cf3280` |
| inih | 6 | `BSD-3-Clause` | https://github.com/benhoyt/inih | `2bbdec4a366c8c39746ee0982e7ca0febbb044b6` |
| jansson | 7 | `MIT` | https://github.com/akheron/jansson | `851a2145e3256f2e67e5dfe24b0e456bf198b741` |
| jsmn | 5 | `MIT` | https://github.com/zserge/jsmn | `25647e692c7906b96ffd2b05ca54c097948e879c` |
| libb64 | 5 | `LicenseRef-libb64-public-domain` | https://github.com/libb64/libb64 | `d86057c7382913ffc4ce82a9e71cec639267d130` |
| libbsd | 11 | `BSD-3-Clause AND BSD-2-Clause AND ISC` | https://gitlab.freedesktop.org/libbsd/libbsd.git | `8f59221c4f0383153a7c7b499fbd1344cd9ad0f1` |
| libdeflate | 5 | `MIT` | https://github.com/ebiggers/libdeflate | `92e6a0db9fa848d742f9eb286c92afc60f2c3dda` |
| libdisplayinfo | 31 | `MIT` | https://gitlab.freedesktop.org/emersion/libdisplay-info.git | `0.2.0` |
| libpcap | 14 | `BSD-3-Clause` | https://github.com/the-tcpdump-group/libpcap | `libpcap-1.10.6`, `libpcap-1.8.1` |
| libpng | 49 | `Libpng-2.0` | https://github.com/pnggroup/libpng | `v1.6.58` |
| libslirp | 20 | `BSD-3-Clause AND MIT` | https://gitlab.freedesktop.org/slirp/libslirp.git | `v4.9.1` |
| libsodium | 10 | `ISC` | https://github.com/jedisct1/libsodium | `60b751cd14418fae2d17e6f1003e43622b3e5a25` |
| libuv | 3 | `MIT` | https://github.com/libuv/libuv | `418f07200b3f2ebddd92311f90956ac11bb22e80` |
| lmdb | 6 | `OLDAP-2.8` | https://github.com/LMDB/lmdb | `253ba5219172531b719bc14fee6b4aa1a2a5c4a5` |
| lua | 6 | `MIT` | https://github.com/lua/lua | `8cb93bada561977eb370819e39d7d644e5fd0a3f` (licence in file headers) |
| lwip | 9 | `BSD-3-Clause` | https://github.com/lwip-tcpip/lwip | `d08f4773edd0182b7910fc8f046eed82ffcd67c9` |
| lz4 | 4 | `BSD-2-Clause` | https://github.com/lz4/lz4 | `v1.9.4` |
| md4c | 18 | `MIT` | https://github.com/mity/md4c | `481fbfbdf72daab2912380d62bb5f2187d438408` |
| musl | 10 | `MIT` | https://git.musl-libc.org/git/musl | `b1efda5b91735e33635376ca11c9b497a1c66e39` |
| nanopb | 4 | `Zlib` | https://github.com/nanopb/nanopb | `5cfa739e2ed1dd5cbd64c65c73723c93832084c8` |
| nghttp2 | 3 | `MIT` | https://github.com/nghttp2/nghttp2 | `7e10fcf3c58e692902939bab8f898bdd9ec9cff7` |
| oniguruma | 4 | `BSD-2-Clause` | https://github.com/kkos/oniguruma | `f95747b462de672b6f8dbdeb478245ddf061ca53` |
| pcre2 | 4 | `BSD-3-Clause WITH PCRE2-exception` | https://github.com/PCRE2Project/pcre2 | `7ce956bb18ffeedb548f5f175b4fa49af8e18166` |
| quickjs | 3 | `MIT` | https://github.com/bellard/quickjs | `84e723f1ace5e3823cef8149dd0f890fe74b77ce` (excerpt) |
| sqlite | 9 | `blessing` | https://github.com/sqlite/sqlite | `43a48f77585a88940c727f33682151418f544059` |
| tinf | 9 | `Zlib` | https://github.com/jibsen/tinf | `57ffa1f1d5e3dde19011b2127bd26d01689b694b` |
| tinycbor | 9 | `MIT` | https://github.com/intel/tinycbor | `213155c8729b07dea836c5ac6e807a089486bf7b` |
| utf8proc | 5 | `MIT` | https://github.com/JuliaStrings/utf8proc | `f72a4023617e2d879f2ca93086fd02bc7e3149fe` |
| yyjson | 16 | `MIT` | https://github.com/ibireme/yyjson | `68d08a59faff64c598a84e6cc75e9df5699db44a` |
