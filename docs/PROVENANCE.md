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

