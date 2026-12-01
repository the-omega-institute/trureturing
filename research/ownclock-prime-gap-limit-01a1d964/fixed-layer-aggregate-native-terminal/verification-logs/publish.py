import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

root = Path.cwd()
common = "/Users/macstudio/omega/trureturing/.git"
base = "af1836a60e657a193885a0804dd6cea1044a7d89"
attempt = Path("/Users/macstudio/.sshx/6b02ac7e7313a6074f16a759/attempt-1")
research = Path("/Users/macstudio/omega/research/rh-formalization-20261101/"
                "ownclock-prime-gap-limit-01a1d964")
out = research / "fixed-layer-aggregate-native-verification"
run = attempt / "fixed-layer-aggregate-run"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def read(path):
    return json.loads(path.read_bytes())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def artifact(path):
    return {"path": str(path), "sha256": sha(path), "bytes": path.stat().st_size}

def publish(path, data):
    tmp = path.with_name(path.name + ".tmp")
    with tmp.open("xb") as file:
        file.write(data)
        file.flush()
        os.fsync(file.fileno())
    os.replace(tmp, path)

def encode(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()

verification = read(run / "verify-final.log")
assert root == Path("/Users/macstudio/omega/trureturing-01a1d964")
assert git("rev-parse", "HEAD") == base
assert git("rev-parse", "--path-format=absolute", "--git-common-dir") == common
assert not git("diff", "--name-only")
assert not git("diff", "--cached", "--name-only")
assert set(git("ls-files", "--others", "--exclude-standard").splitlines()) == set(verification["source_sha256"])
prefreeze = read(run / "verify-prefreeze.log")
assert all(verification["source_sha256"][p] == v for p, v in prefreeze["source_sha256"].items())

checks = {}
commands = {
    "seed-21": "make lean-cache-ensure FULL_BUILD=1",
    "d5-01": "make lean LEAN_TARGETS=D5.S3.Arith.Robin.PriceRecord.FixedLayerAggregate",
    "dotnet": "make -C tools dotnet",
}
for label in ("seed-21", "d5-01", "d5-02", "reg-01", "report-prepare", "report",
              "emit", "emit-02", "verify-prefreeze", "header", "header-02", "freeze",
              "freeze-member", "verify-final", "filemap", "filemap-02", "check-current", "check-delta"):
    command = commands.get(label)
    if command is None:
        command = (run / f"{label}.command").read_text().strip()
    checks[label] = {
        "exit": int((run / f"{label}.exit").read_text()),
        "command": command,
        "log": artifact(run / f"{label}.log"),
    }
for label in ("seed-21", "d5-02", "reg-01", "report-prepare", "report", "emit-02",
              "verify-prefreeze", "header-02", "freeze", "freeze-member",
              "verify-final", "filemap-02", "check-current"):
    assert checks[label]["exit"] == 0, checks[label]
delta = read(run / "delta-summary.json")
assert delta["raw_exit"] == checks["check-delta"]["exit"]
assert delta["blocking_diagnostics"] == []
source_artifacts = []
for relative, expected in verification["source_sha256"].items():
    path = root / relative
    durable = out / "source" / relative
    assert sha(path) == expected
    durable.parent.mkdir(parents=True, exist_ok=True)
    if not durable.exists():
        shutil.copyfile(path, durable)
    assert sha(durable) == expected
    source_artifacts.append({"repository_path": relative, **artifact(durable)})

for family in ("aggregate.report.json", "aggregate-d5.report.json"):
    report = out / family
    assert (out / (family + ".sha256")).read_text().split()[0] == sha(report)
    assert read(out / (family + ".provenance.json"))["report_sha256"] == sha(report)

reused = research / "sharp-native-verification/rule.report.json"
provenance = Path(str(reused) + ".provenance.json")
rule_input = read(provenance)
assert rule_input["report_sha256"] == sha(reused)
assert all(sha(root / file) == digest for file, digest in rule_input["inputs"]["files"].items())

(out / "verification.json").write_bytes(encode(verification))
for name in ("changed.paths", "reports.paths"):
    shutil.copyfile(run / name, out / name)
manifest = out / "evidence.sha256"
files = sorted(p for p in out.rglob("*") if p.is_file() and p != manifest)
manifest.write_text("".join(f"{sha(path)}  {path.relative_to(out)}\n" for path in files))

theorems = verification["theorems"]
theorems["actual_integer_infimum_all_fixed_layers"]["checked_limit"] = (
    "For every fixed natural m >= 2, H^((m-1)/m) log H times "
    "(I(P) - sum_{2 <= j <= m} A_j(P)) tends to 0 as P tends to infinity.")
theorems["actual_integer_infimum_fixed_layer_residual"]["checked_limit"] = (
    "For every fixed natural m >= 2, H^((m-1)/m) log H times "
    "(I(P) - sum_{2 <= j < m} A_j(P)) tends to (m/(m-1)) m^(1/m) as P tends to infinity.")
for theorem in theorems.values():
    theorem["proof_shape"] = "content"
    theorem["admission_basis"] = "escape-witness"
draft = artifact(research / "fixed-layer-aggregate-port-source/FixedLayerAggregate.lean")
assert draft["sha256"] == "368a24817be82fa67228f74ef0c8ce7e4024524bcb9515b8012ae180d2c3569b"
conclusion = {
    "stage": "implementation",
    "status": "implemented_compiled_registered_and_frozen_locally",
    "worktree": str(root),
    "git_common_dir": common,
    "verified_dev_base": base,
    "base_prs": [33173, 33162],
    "toolchain": {"lean": (root / "lean-toolchain").read_text().strip(),
                  "python": sys.version.split()[0], "python_path": sys.executable},
    "draft": draft,
    "theorems": theorems,
    "definitions": {
        "H": "prefixH(P) = theta(Nat.primesLE P)",
        "I": "integerInfimum(Nat.primesLE P) = sInf of phi minus baseline over all integer exponent vectors positive on the prime prefix",
        "A_j": "activationLayer j P = sum over primes p <= P of min(prefixPrice(P)*log(p), 1/p^j)",
        "prefixPrice": "1/(H*log H)"
    },
    "finite_estimates": {
        "omitted_layers": "The cap is m + ceil(log(2H)/log 2) + 1 up to H^(1/(m+1)) and m above. The total exact omitted marginal is between zero and ((3+2/log 2)*log 4+4)/H^(m/(m+1)).",
        "reciprocal_clipping": "The per-layer clipping discrepancy is zero up to H^(1/j) and its finite sum is at most 2/H.",
        "nonlinear_infimum": "The tangent comparison uses the full admissible integer image. On the eventual H^(-1/2) sublevel, the tangent minimum exceeds the nonlinear infimum by at most 16 log H/H.",
        "escape_witness": "The live absolute residual bound is (16+2m) log H/H + ((3+2/log 2)*log 4+4)/H^(m/(m+1)). The second theorem consumes the proved zero limit and removes exactly the last summand before applying the existing activation-layer limit.",
    },
    "direct_frozen_imports": verification["direct_frozen_imports"],
    "registrations": verification["registrations"],
    "freeze_state": verification["freeze_state"],
    "scoped_report": verification["scope"],
    "freeze_input_report": artifact(out / "aggregate-d5.report.json"),
    "reused_ci_rule_report": {**artifact(reused), "provenance": artifact(provenance),
                              "matching_input_source_files": len(rule_input["inputs"]["files"])},
    "local_exits": checks,
    "delta_check": delta,
    "source_artifacts": source_artifacts,
    "materials_manifest": artifact(manifest),
    "retention": {"worktree": "retained for orchestrator handoff", "transient_logs": str(run),
                  "durable_artifacts": str(out)},
    "publication": {"commits": 0, "pushes": 0, "pull_requests": 0,
                    "remote_required_checks": "outside this worker's local verification"},
}
envelope = {"conclusion": conclusion, "log_ref": str(attempt / "worker.stdout.log")}
assert Path(envelope["log_ref"]).is_file()
publish(attempt / "result.json", encode(envelope))
assert set(read(attempt / "result.json")) == {"conclusion", "log_ref"}
publish(attempt / "completion.sentinel", b"complete\n")
