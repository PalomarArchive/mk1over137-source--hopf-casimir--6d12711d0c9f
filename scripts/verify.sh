#!/usr/bin/env bash
# Check Solution.lean against Challenge.lean with the Lean kernel, NanoDa and con-ron.
# Needs Linux with bubblewrap, Python 3 and the Lean toolchain named in lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."

for tool in bwrap lake lean python3; do
  command -v "$tool" >/dev/null || { echo "missing tool: $tool" >&2; exit 1; }
done

# The definitions in Challenge.lean and HopfCasimir/Defs.lean must agree word for word.
python3 -I - <<'PY'
defs = open("HopfCasimir/Defs.lean", encoding="utf-8").read()
block = defs.split("-- BEGIN DEFINITIONS\n")[1].split("-- END DEFINITIONS")[0]
if block not in open("Challenge.lean", encoding="utf-8").read():
    raise SystemExit("Challenge.lean and HopfCasimir/Defs.lean have different definitions")
PY

config=$(mktemp --suffix=.json)
trap 'rm -f "$config"' EXIT
python3 -I - "$(lean --print-prefix)" "$config" <<'PY'
import json, sys
prefix, target = sys.argv[1:]
config = json.load(open("comparator.json", encoding="utf-8"))
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
json.dump(config, open(target, "w", encoding="utf-8"))
PY

lake exe cache get
# Comparator asks for a clean build. This removes earlier output of the project itself only.
rm -rf .lake/build
lake comparator --config "$config"
