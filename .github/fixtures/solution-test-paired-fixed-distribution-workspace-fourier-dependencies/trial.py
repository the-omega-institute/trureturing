"""Exercise the pinned dependency cache and the original native Fourier evidence commands."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "solution-guide"
out.mkdir()
mode, head = sys.argv[1:3]


def save(name, payload):
    (out / (name + ".json")).write_text(json.dumps(payload, indent=2) + "\n")


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()


def execute(name, argv, cwd, env=None, timeout=None):
    start = time.monotonic()
    with (out / (name + ".stdout")).open("wb") as stdout, (out / (name + ".stderr")).open("wb") as stderr:
        completed = subprocess.run(argv, cwd=cwd, env=env, stdout=stdout, stderr=stderr, timeout=timeout)
    save(name, {"argv": argv, "cwd": str(cwd), "exit": completed.returncode, "seconds": time.monotonic() - start})
    completed.check_returncode()


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


assert git(root, "rev-parse", "HEAD") == head
pin_file = root / "Meta/tools-release.json"
pin = json.loads(pin_file.read_text())
save("pin", pin)
if mode == "source":
    pin_file.unlink()
    guide = (root / "docs/CONTRIBUTING.md").read_text()
    section, = re.findall(r"(?ms)^### Test the full managed solution\n(.*?)(?=^### )", guide)
    snippet, = re.findall(r"(?ms)^```sh\n(.*?)\n```$", section)
    setup, final = snippet.rsplit("\n", 1)
    assert final.strip().endswith('make -C "$solution_checkout/tools" test')
    assert setup.rstrip().endswith("&&") and pin["source_sha"] in setup
    execute("guide-setup", ["/bin/bash", "-c", setup + '\n  printf "%s\\n" "$solution_checkout" > "$RUNNER_TEMP/solution-guide/workspace"'], root)
    host = Path((out / "workspace").read_text().strip())
    assert git(host, "write-tree", "--prefix=tools/") == git(host, "rev-parse", pin["source_sha"] + ":tools")
else:
    assert mode == "archive"
    execute("normal-install", ["make", "install-tools"], root)
    assert (root / "tools/.release-sha256").read_text().strip() == pin["sha256"]
    host = root

assert git(host, "rev-parse", "HEAD") == head
fixtures = json.loads((host / "tools/tests/StrataLint.DeclaredTemplate.Tests/FourierBridgeSourceInputs.json").read_text())
module_path = Path(fixtures["integer-character"])
module = ".".join(module_path.with_suffix("").parts)
mirror = "Reg." + module
roots = [host / module_path, host / "Reg" / module_path]
deps = sorted({name for p in roots for name in re.findall(r"(?m)^\s*(?:public\s+)?import\s+(Mathlib\.[\w.]+)\b", p.read_text())})
assert deps
passport = host / "lake-manifest.json"
pinned, = [entry for entry in json.loads(passport.read_bytes())["packages"] if entry["name"] == "mathlib"]
packages = host / ".lake/packages"
library = packages / "mathlib/.lake/build/lib/lean"
def oleans():
    return {name: file.stat().st_size if file.is_file() else None for name in deps
            for file in [library / (name.replace(".", "/") + ".olean")]}
identity = {"head": head, "tools_source": pin["source_sha"], "platform": sys.platform,
            "toolchain": (host / "lean-toolchain").read_text().strip(), "manifest": sha(passport),
            "mathlib": pinned["rev"], "modules": deps, "before": oleans(),
            "inputs": {str(p.relative_to(host)): sha(p) for p in roots},
            "worker": sha(host / "tools/lean-inspector/build_inputs.py")}
save("dependency-inputs", identity)
execute("mathlib-cache", ["lake", "exe", "cache", "get", *deps], host,
        os.environ | {"MATHLIB_NO_CACHE_ON_UPDATE": "1"})
after = oleans()
save("dependency-result", {"after": after, "revision": git(packages / "mathlib", "rev-parse", "HEAD")})
assert all(after.values()) and git(packages / "mathlib", "rev-parse", "HEAD") == pinned["rev"]
assert sha(passport) == identity["manifest"]
execute("native-prepare", ["/bin/bash", "tools/scripts/report/report-supervisor.sh", "--role",
        "source-evidence-prepare", "--", "make", "lean-report-prepare", "LEAN_TARGETS=" + module + " " + mirror], host)
execute("native-facets", ["/bin/bash", "tools/scripts/worktree/lean-cache-run.sh", "lake", "-d",
        "tools/lean-inspector-reg", "build", "+" + module + ":report", "+" + mirror + ":report"], host, timeout=300)
artifacts = {name: sha(host / ".lake/build/lean-inspector/modules" / (name + ".zip")) for name in (module, mirror)}
save("native-artifacts", {"reports": artifacts, "fixture": "integer-character"})
