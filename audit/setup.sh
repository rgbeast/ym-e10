#!/bin/bash
# Run from the repository root with a fresh build/v432.
set -euo pipefail
mkdir -p build/v432
root=$PWD
source audit/env.sh
cd "$base"
rev=c1bb5a5566b2bad9d593980d470439f815895317
curl -fsSL --retry 3 "https://codeload.github.com/yang-mills-group/OpenAI-YM-20261104/tar.gz/$rev" -o ym.tgz
curl -fsSL --retry 3 https://github.com/leanprover/lean4/releases/download/v4.32.0/lean-4.32.0-linux.tar.zst -o lean.tar.zst
grep -E ' (ym.tgz|lean.tar.zst)$' "$root/audit/downloads.sha256" | sha256sum -c -
mkdir -p original lean
tar xzf ym.tgz --strip-components=2 -C original "OpenAI-YM-20261104-$rev/lean"
tar -I zstd -xf lean.tar.zst -C lean --strip-components=1 --exclude='*.a' --exclude='*.ilean' --exclude='*/src/*'
cp original/{lean-toolchain,lakefile.toml,lake-manifest.json} .
python3 "$root/audit/fetch.py"
sha256sum -c "$root/audit/downloads.sha256"
(cd original && python3 "$root/audit/deps.py" >../deps)
cd "$root"
bash audit/cache.sh
