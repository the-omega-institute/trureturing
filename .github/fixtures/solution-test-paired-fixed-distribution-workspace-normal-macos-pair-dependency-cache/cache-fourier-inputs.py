"""Exercise the pinned dependency cache and the original native Fourier evidence commands."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

out = Path(os.environ["RUNNER_TEMP"]) / "solution-guide"
out.mkdir(exist_ok=True)
host = Path(sys.argv[1]).resolve()
head = sys.argv[2]
assert re.fullmatch(r"[0-9a-f]{40}", head)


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
identity = {"head": head, "tools_source": sys.argv[3], "platform": sys.platform,
            "toolchain": (host / "lean-toolchain").read_text().strip(), "manifest": sha(passport),
            "mathlib": pinned["rev"], "modules": deps, "before": oleans(),
            "inputs": {str(p.relative_to(host)): sha(p) for p in roots},
            "worker": sha(host / "tools/lean-inspector/build_inputs.py")}
save("dependency-inputs", identity)
def project_outputs():
    folders = {".lake/build/lib/lean/D5": "*.olean", ".lake/build/lean-inspector/modules": "*.zip"}
    return {str(p.relative_to(host)): sha(p) for folder, pattern in folders.items()
            for p in (host / folder).rglob(pattern) if p.is_file()}

before_project = project_outputs()
execute("mathlib-cache", ["lake", "exe", "cache", "get", *deps], host,
        os.environ | {"MATHLIB_NO_CACHE_ON_UPDATE": "1"})
after = oleans()
save("dependency-result", {"after": after, "revision": git(packages / "mathlib", "rev-parse", "HEAD")})
assert all(after.values()) and git(packages / "mathlib", "rev-parse", "HEAD") == pinned["rev"]
assert sha(passport) == identity["manifest"]

after_project = project_outputs()
save("project-outputs", {"before": before_project, "after": after_project})
assert before_project == after_project
