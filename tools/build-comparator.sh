#!/usr/bin/env bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# Build leanprover/comparator and lean4export for this repository's Lean.
#
# usage: tools/build-comparator.sh DEST_DIR
#
# comparator releases in lockstep with Lean: the tag `v<lean version>` of
# comparator matches the toolchain in ./lean-toolchain. lean4export must use
# the very same Lean: it reads the .olean files this project builds, and a
# version mismatch can mis-parse an export silently.
#
# DEST_DIR receives bin/{comparator,lean4export}, and `revision` and
# `toolchain` files recording what was built. Needs network (GitHub) and
# elan.
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: $0 DEST_DIR" >&2
  exit 2
fi

root=$(cd "$(dirname "$0")/.." && pwd -P)
dest=$1
[[ $dest = /* ]] || dest="$PWD/$dest"
mkdir -p "$(dirname "$dest")"
if [[ $dest == "$root" || $dest == "$root/"* ]]; then
  echo "DEST_DIR must be outside the repository" >&2
  exit 2
fi

toolchain=$(tr -d '[:space:]' <"$root/lean-toolchain")
tag=${toolchain##*:} # leanprover/lean4:v4.35.0 -> v4.35.0
repository=https://github.com/leanprover/comparator

tmp=$(mktemp -d "${dest}.tmp.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

git clone --quiet "$repository" "$tmp/comparator"
if ! git -C "$tmp/comparator" checkout --quiet "refs/tags/$tag" 2>/dev/null; then
  echo "comparator has no tag $tag; tags available:" >&2
  git -C "$tmp/comparator" tag --list 'v4.*' | sort -V | tail -5 >&2
  exit 1
fi
printf '%s\n' "$toolchain" >"$tmp/comparator/lean-toolchain"

# No `lake update`: it would re-resolve the lean4export revision pinned by
# the tag's lake-manifest.json.
(cd "$tmp/comparator" && lake build)

# The build above made lean4export only as a library; build its executable,
# with its toolchain forced to ours first.
export4=$tmp/comparator/.lake/packages/lean4export
printf '%s\n' "$toolchain" >"$export4/lean-toolchain"
(cd "$export4" && lake build lean4export)

mkdir -p "$tmp/bin"
cp "$tmp/comparator/.lake/build/bin/comparator" "$tmp/bin/"
cp "$export4/.lake/build/bin/lean4export" "$tmp/bin/"
# Upstream's no-op landrun stand-in. Only for runs already confined by our
# own sandbox (bwrap); never put it on PATH as `landrun`.
cp "$tmp/comparator/scripts/fake-landrun.sh" "$tmp/bin/"

git -C "$tmp/comparator" rev-parse HEAD >"$tmp/revision"
git -C "$export4" rev-parse HEAD >"$tmp/lean4export-revision"
printf '%s\n' "$toolchain" >"$tmp/toolchain"

rm -rf "$dest"
mv "$tmp" "$dest"
trap - EXIT
echo "comparator build: $dest ($toolchain, comparator $tag $(cat "$dest/revision"))"
