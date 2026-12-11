"""Reproduce the recorded compiled proof dependencies at the original PR revision."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

fixture = Path(__file__).resolve().parent
subject, number, output = sys.argv[1:]
host = Path(subject).resolve()
out = Path(output).resolve()
out.mkdir(parents=True, exist_ok=True)
spec = json.loads((fixture / "historical.json").read_bytes())[number]
env = os.environ | {"WORK": str(out / "work"), "PYTHONDONTWRITEBYTECODE": "1"}
prefix = "tools/scripts/agent/"
module = spec["module"]


def run(label, argv, expected=0):
    with (out / (label + ".stdout")).open("wb") as stdout, (out / (label + ".stderr")).open("wb") as stderr:
        result = subprocess.run(argv, cwd=host, env=env, stdout=stdout, stderr=stderr)
    if result.returncode != expected:
        raise RuntimeError(f"{label} returned {result.returncode}: " + (out / (label + ".stderr")).read_text(errors="replace")[-1800:])
    return (out / (label + ".stdout")).read_bytes()


assert run("revision", ["git", "rev-parse", "HEAD"]).decode().strip() == spec["head"]
for path, digest in spec["subjects"].items():
    assert sha256((host / path).read_bytes()).hexdigest() == digest, path
run("upstream", ["git", "update-ref", "refs/remotes/origin/dev", spec["base"]])
assert run("merge-base", ["git", "merge-base", "origin/dev", "HEAD"]).decode().strip() == spec["base"]
imports = spec["imports"]
lake = ["lake"]
run("toolchain", lake + ["env", "lean", "--version"])
manifest = json.loads((host / "lake-manifest.json").read_bytes())["packages"]
for package in manifest:
    commit = subprocess.check_output(["git", "-C", host / ".lake/packages" / package["name"], "rev-parse", "HEAD"], text=True).strip()
    assert commit == package["rev"], package["name"]
run("mathlib", lake + ["exe", "cache", "get", *imports])
run("build", lake + ["build", module])
edge = prefix + "deposit-evidence/proof-edges.sh"
wrapper = ["bash", prefix + "lean-exclusive.sh"]
argv = ["bash", edge, str(host), module, str(out / "proof.json")]
output = run("extraction", (wrapper if number == "19348" else []) + argv)
assert b"EDGES_OK " in output
if number == "19348":
    run("slot-tests", wrapper + ["--selftest"])
    run("direct", [*argv[:-1], str(out / "direct.json")])
    assert (out / "proof.json").read_bytes() == (out / "direct.json").read_bytes()
table = run("table", ["bash", prefix + "deposit-evidence/shapes.sh", str(host), module])
assert b"EDGES_OK " in (out / "table.stderr").read_bytes()
proof = json.loads((out / "proof.json").read_bytes())
assert proof["module"] == module and proof["edges"].pop("direction") == "consumer->prerequisite"
keys = proof["kinds"].keys()
assert all(proof[key].keys() == keys for key in ("edges", "numeric_certificate", "axioms", "external_deps"))
assert all(isinstance(value,bool) for value in proof["numeric_certificate"].values())
source = (host / (module.replace(".", "/") + ".lean")).read_text()
authored = {m.group(2) for m in runpy.run_path(str(host / prefix / "deposit-evidence/facts.py"))["AUTHORED"].finditer(source)}
names = sorted(set(re.findall(r"^\| `([^`]+)` \|", table.decode(), re.M)))
assert names and set(names) <= authored and set(names) <= keys
axioms = {name: sorted(proof["axioms"][name]) for name in names}
assert axioms["result"] == ["Classical.choice", "Quot.sound", "propext"]
external = sum(map(len, proof["external_deps"].values()))
assert external == 0
if number == "19625":
    assert len(keys) == 81 and set(names) == set(spec["expected_names"]), (len(keys), names)
    assert axioms["IsRegularElement"] == ["propext"]
else:
    assert axioms["Contains"] == axioms["HasStatus"] == []
(out / "accepted.json").write_text(json.dumps(dict(pr=int(number),revision=spec["head"],module=module,
    constants=len(keys),authored=names,axioms=axioms,external=external,
    extraction=output.decode().strip(),edges=sha256((out/"proof.json").read_bytes()).hexdigest(),
    table=sha256(table).hexdigest()),indent=2)+"\n")
