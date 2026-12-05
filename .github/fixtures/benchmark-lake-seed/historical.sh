#!/usr/bin/env bash
set -euo pipefail
binary=$1
host=$(cd "$2" && pwd)
selected=$(cd "$3" && pwd)
candidate=$4
mkdir -p "$5"
area=$(cd "$5" && pwd)
shift 5
test "$(git -C "$selected" rev-parse HEAD)" = "$candidate"
export MSBUILDDISABLENODEREUSE=1 DOTNET_CLI_USE_MSBUILD_SERVER=0 UseSharedCompilation=false
export SCRIBE_DOTNET="$(python3 -c 'import os, shutil; print(os.path.realpath(shutil.which("dotnet")))')"
export LEAN_NUM_THREADS=1 FULL_BUILD=0 STRATALINT_ACCEPT_COLD_BUILD=1 LAKE_ARTIFACT_CACHE=false
cd "$host"
test "$(git rev-parse HEAD)" = 854c1eac3911ec9a2e0a4dfd5da2082a1a50b90a
test "$(git rev-parse HEAD^1)" = fdbb4264f5d082a0b88732b3a7044a40ec2a04d2
for path in Meta/tools-release.json Meta/FILEMAP.toml lean-report-inputs.json; do
    git -C "$selected" show "HEAD:$path" > "$path"
done
"$BENCHMARK_PROJECTOR" "$selected" "$candidate" "$host" "$(git rev-parse HEAD)" > "$area/producer-paths"
"$BENCHMARK_PROJECTOR" paired-filemap "$selected" "$candidate" "$host" "$(git rev-parse HEAD)" > "$area/paired-filemap"
cp "$area/paired-filemap" Meta/FILEMAP.toml
issuer=$(python3 -c 'import json; print(json.load(open("Meta/tools-release.json"))["source_sha"])')
if [[ "$candidate" = fa89d07ae8da7d571fb6e2bdfa6cb15d9f600e2d ]]; then
    test "$issuer" = 2357651bf339ec2e691a62f4a8dc8445a09276d4
fi
make install-tools
make -C tools dotnet DOTNET_PROJECT=tools/StrataLint.Scribe/StrataLint.Scribe.csproj
make -C tools dotnet DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj
reader="$PWD/tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll"
test -f "$reader"
python3 -B tools/benchmarks/scoped_report.py plan --area "$area" --scope 218
release=lean-modules-421806efbc64ae57be75f35f051c07e8327d8b36
restore_candidate() {
    "$binary" restore-lake-seed --repository "$PWD" --targets-file "$area/targets" \
        --issuer "$issuer" --utility-reader "$reader" --version "$release"
}
restore_candidate > "$area/adopted.json"
mv .lake/build "$area/adopted-products"
python3 tools/scripts/worktree/lean_module_cache.py --repository "$PWD" restore --lake-seed \
    --targets-file "$area/targets" --version "$release" > "$area/rollback.json"
diff -qr "$area/adopted-products" .lake/build
cmp "$area/adopted.json" "$area/rollback.json"
mv .lake/build "$area/rollback-products"
restore_candidate > "$area/restored.json"
diff -qr "$area/adopted-products" .lake/build
cmp "$area/adopted.json" "$area/restored.json"
python3 - "$area" "$candidate" "$issuer" <<'PY'
import json
from pathlib import Path
import sys

area, candidate, issuer = sys.argv[1:]
result = json.loads((Path(area) / "adopted.json").read_bytes())
assert result["requested"] == 222 and result["reports_requested"] == 218, result
assert result["compiler_seeded"] + result["compiler_restored"] > 0, result
print("Benchmark seed parity " + json.dumps(dict(candidate=candidate, issuer=issuer, restore=result), sort_keys=True))
PY
