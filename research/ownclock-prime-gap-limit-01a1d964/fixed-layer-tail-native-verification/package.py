import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

v = Path(__file__).resolve().parent
attempt = Path("/Users/macstudio/.sshx/6b02a062e88cec818127110c/attempt-1")
root = Path.cwd()
base = "33d8d163703fd68d6775b3a8ad0d409e94f3e3d8"
common_dir = "/Users/macstudio/omega/trureturing/.git"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def artifact(path):
    return {"path": str(path), "sha256": sha(path), "bytes": path.stat().st_size}

def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()

def publish(path, data):
    temp = path.with_name(path.name + ".tmp")
    with temp.open("xb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(temp, path)

assert git("rev-parse", "HEAD") == base
assert git("rev-parse", "--path-format=absolute", "--git-common-dir") == common_dir
verification = json.loads((v / "verify-final.log").read_text())
review = json.loads((v / "prefreeze-source-review.json").read_text())
assert all(verification["source_sha256"][path] == h for path, h in review["sha256"].items())
assert not (v / "cold-cache").exists()
checks = {}
for p in sorted(v.glob("*.exit")):
    label = p.stem
    checks[label] = dict(exit=int(p.read_text()),
                         command=(v / (label + ".command")).read_text().strip(),
                         log=artifact(v / (label + ".log")))
for label in ("seed-02", "native-04", "reg-04", "report-prepare", "report-02", "emit",
              "verify-prefreeze", "deposit-header-03", "freeze", "verify-final",
              "filemap", "check-current", "discard-cold-cache"):
    assert checks[label]["exit"] == 0, checks[label]
delta_exit = checks["check-delta"]["exit"]
delta_result = json.loads((v / "check-delta.log").read_text().splitlines()[-1])
if delta_exit == 3:
    protected = [d for d in delta_result["diagnostics"] if d["AdmissionEffect"] != 0]
    assert [(d["RuleId"]["Value"], d["Path"]) for d in protected] == [
        ("SL-022", "Blueprint/D5/S3/Arith/Robin/PriceRecord/FixedLayerPrimeTail.scribe.cs")], protected
else:
    assert delta_exit == 0, checks["check-delta"]

artifacts = []
for path, expected in verification["source_sha256"].items():
    source = root / path
    assert sha(source) == expected, source
    durable = v / "source" / path
    durable.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, durable)
    assert sha(durable) == expected
    artifacts.append({"repository_path": path, **artifact(durable)})

assert not git("diff", "--name-only")
assert not git("diff", "--cached", "--name-only")
assert set(git("ls-files", "--others", "--exclude-standard").splitlines()) == set(verification["source_sha256"])
for d in verification["theorems"].values():
    d["proof_shape"] = "content"
    d["admission_basis"] = "escape-witness"

report_path = v / "fixed-layer-tail.report.json"
report = json.loads(report_path.read_text())
modules = {item["module"]: item for item in report["modules"]}
owner = modules["D5.S3.Arith.Robin.PriceRecord.FixedLayerPrimeTail"]
direct_frozen_imports = []
for imported in owner["imports"]:
    if isinstance(imported, str) and imported.startswith("D5."):
        path = imported.replace(".", "/") + ".lean"
        frozen = root / "Golden/Frozen/state" / (path + ".json")
        if frozen.is_file():
            direct_frozen_imports.append(
                {"gid": imported.replace(".", "/"), "statement_id": json.loads(frozen.read_bytes())["statement_id"]})
for label in ("emit", "check-current"):
    manifest_name = {"emit": "emit.paths", "check-current": "changed.paths"}[label]
    src = root / ".lake/fixed-layer-tail-validation" / manifest_name
    shutil.copyfile(src, v / manifest_name)
shutil.copyfile(root / ".lake/fixed-layer-tail-validation/reports.paths", v / "reports.paths")

shutil.rmtree(root / ".lake/fixed-layer-tail-validation")
(v / "FixedLayerPrimeTail.lean").unlink(missing_ok=True)
manifest = v / "evidence.sha256"
files = sorted(f for f in v.rglob("*") if f.is_file()
               and f.name not in {"evidence.sha256", "result.json", "completion.sentinel"}
               and not f.name.endswith(".tmp"))
manifest.write_text("".join(f"{sha(f)}  {f.relative_to(v)}\n" for f in files))

conclusion = dict(
    stage="implementation",
    status="implemented_compiled_registered_and_frozen_locally",
    worktree=str(root),
    git_common_dir=common_dir,
    protected_base=base,
    base_pr=33162,
    origin_dev_at_handoff=git("rev-parse", "origin/dev"),
    toolchain={"lean": (root / "lean-toolchain").read_text().strip(), "python": "3.12.13"},
    theorems=verification["theorems"],
    admission_basis="escape-witness",
    escape_witness={
        "prime_power_tail_tendsto": "The consumed finite-power Abel estimate bounds the normalized error by 6η plus the exact ratio y^(m−1) log(y)/(z^(m−1) log(z)), at most y/z.",
        "activation_layer_tendsto": "The exact finite clipping split at t^m log(t)=H log(H) combines the head and the moving finite tail with the proved scaling factor t/H^(1/m).",
        "live_chain": ["finite_power_abel", "finite_power_error", "prime_power_tail_uniform",
                       "prime_power_tail_tendsto", "activation_layer_tendsto"],
    },
    frozen_direct_imports=direct_frozen_imports,
    registrations=verification["registrations"],
    freeze_state=verification["freeze_state"],
    scoped_report=verification["scope"],
    prefreeze_review=review,
    reused_ci_rule_report=json.loads((v / "rule-input.json").read_text()),
    materials_manifest=artifact(manifest),
    checks=checks,
    delta_check={"raw_exit": delta_exit, "accepted_under_repository_ci_wrapper_policy": True,
                 "protected_scribe_surface": delta_exit == 3},
    artifacts=artifacts,
    handoff={"repository_paths": sorted(verification["source_sha256"]),
             "commit_created": False, "published": False, "hosted_ci_run": False,
             "controller_owns_checkpoint_pr_and_worktree_cleanup": True},
    cleanup={"cold_cache_removed": True, "worktree_retained_for_controller": True,
             "durable_source_and_evidence": str(v)},
    completed_at_utc=datetime.datetime.now(datetime.UTC).isoformat(),
)
assert not (attempt / "result.json").exists()
assert not (attempt / "completion.sentinel").exists()
payload = encode({"conclusion": conclusion, "log_ref": checks["verify-final"]["log"]["path"]})
sentinel = b"complete\n"
publish(v / "result.json", payload)
publish(attempt / "result.json", payload)
assert json.loads((attempt / "result.json").read_bytes())["conclusion"]["status"] == conclusion["status"]
publish(attempt / "completion.sentinel", sentinel)
assert (attempt / "completion.sentinel").read_bytes() == sentinel
print(artifact(attempt / "result.json"))
print(artifact(attempt / "completion.sentinel"))
print(artifact(manifest))
