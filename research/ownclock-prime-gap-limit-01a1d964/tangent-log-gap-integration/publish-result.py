import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

out = Path(__file__).resolve().parent
attempt = Path("/Users/macstudio/.sshx/6b031f1da5c0c35eb9dd9966/attempt-1")
assert attempt.is_dir()
base = (out / "base.txt").read_text().strip()
assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == base

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def repo(*args):
    return subprocess.check_output(["git", *args])

def publish(path, data):
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)

verification = out / "verification.json"
assert json.loads(verification.read_bytes())["unit_limit_preserved"] == {
    "source_signature": True, "compiled_declaration": True, "registration": True
}
owner = "D5/S3/Arith/Robin/PriceRecord"
expected = set()
for module in ("FixedPriceTangentCorrection", "FixedPriceTangentLogGap"):
    expected.update({
        f"{owner}/{module}.lean",
        f"Reg/{owner}/{module}.lean",
        f"Blueprint/{owner}/{module}.scribe.cs",
        f"Blueprint/{owner}/{module}.md",
        f"Golden/Frozen/state/{owner}/{module}.lean.json",
    })
data = (out / "changed.nul").read_bytes()
changed = {p.decode() for p in data.split(b"\0") if p}
assert changed == expected, (sorted(changed - expected), sorted(expected - changed))

tracked = repo("diff", "--name-only", "-z", base, "--")
untracked = repo("ls-files", "--others", "--exclude-standard", "-z")
assert {p.decode() for p in (tracked + untracked).split(b"\0") if p} == expected
assert not repo("diff", "--cached", "--name-only", "-z", "--")
patch = out / "tangent-log-gap-integration.patch"
with patch.open("wb") as stream:
    stream.write(repo("diff", "--binary", base, "--"))
    for path in sorted(p.decode() for p in untracked.split(b"\0") if p):
        result = subprocess.run(["git", "diff", "--no-index", "--binary", "/dev/null", path],
                                check=False, stdout=subprocess.PIPE)
        assert result.returncode == 1, path
        stream.write(result.stdout)
subprocess.run(["git", "apply", "--check", "--reverse", str(patch)], check=True)

stages = [
    "source-occurrences", "proof-dependencies", "build-judge", "scoped-lean-01",
    "report-prepare", "report-scoped", "verify-compiled", "scribe-emit-scoped",
    "deposit-header", "ledger-align", "ledger-frozen-correction", "ledger-frozen-log-gap",
    "final-plan", "plan-identity", "check-source-final", "content-check", "check-current",
    "check-delta", "filemap", "diff-check", "verify-final",
]
checks = {}
for stage in stages:
    log = out / "logs" / (stage + ".log")
    code = int(log.with_suffix(".exit").read_text())
    if stage == "check-delta" and code == 3:
        rows = [json.loads(line) for line in log.read_text().splitlines()
                if line.startswith('{"executed"')]
        decision, = rows
        assert "SL-022" in decision["executed"]
        diagnostics = decision["diagnostics"]
        assert all(d["AdmissionEffect"] in (0, 2) for d in diagnostics)
        protected = [d for d in diagnostics if d["AdmissionEffect"] == 2]
        assert all(d["RuleId"]["Value"] == "SL-022" for d in protected)
        assert {d["Path"] for d in protected} == {path for path in expected if path.endswith(".scribe.cs")}
    else:
        assert code == 0, (stage, code)
    checks[stage] = {"raw_exit": code, "log": str(log)}

evidence = out / "evidence.sha256"
evidence_items = [verification, patch, out / "final-plan.json", out / "changed.nul"]
evidence_items.extend(out.glob("final.report.json*"))
evidence_items.extend(out.glob("scribe.report.json*"))
evidence_items.extend(Path(row["log"]) for row in checks.values())
evidence_items.extend(Path(row["log"]).with_suffix(suffix)
                      for row in checks.values() for suffix in (".command", ".exit"))
evidence.write_text("".join(f"{sha(path)}  {path}\n" for path in sorted(evidence_items)))
v = json.loads(verification.read_bytes())
conclusion = {
    "stage": "implementation",
    "status": "completed",
    "summary": "Integrated the exact all-orders Robin minimizer gap and preserved the prior unit-limit statement, compiled identity and registration.",
    "worktree": str(Path.cwd()),
    "protected_base": base,
    "source_files": {path: "sha256:" + sha(Path(path)) for path in sorted(changed)},
    "theorems": v["theorems"],
    "registrations": {
        name: {"state": row["state"], "bridge_kind": row["bridge_kind"],
               "continuation_kind": row["escape_continues"]["kind"],
               "certificate": row["certificate"]["evidence_ref"]}
        for name, row in v["registrations"].items()
    },
    "frozen": v["frozen"],
    "proof_shape": v["proof_shape"],
    "unit_limit_preserved": v["unit_limit_preserved"],
    "report": v["report"],
    "checks": checks,
    "delta_semantics": (
        "Raw exit 3 records SL-022 protected-surface change with a passing content certificate. "
        "Repository CI normalizes this outcome to success after the other obligations have passed."
        if checks["check-delta"]["raw_exit"] == 3 else "Raw exit 0 admits the checked delta."
    ),
    "scope_recovery": "The Blueprint emit and deposit header consumers required the narrower D5 report. Canonical make emit produced and verified it. The final CI report served content-check and admission.",
    "admission_retry": "Concurrent admission verification contended for the local cache guard. The delta check reran after check-current exited.",
    "pre_freeze_review": "Independent read-only review confirmed the source theorem, preserved unit-limit signature, both live helper consumers, and Scribe fidelity.",
    "sl022_protected_paths": [d["Path"] for d in protected] if checks["check-delta"]["raw_exit"] == 3 else [],
    "patch": str(patch),
    "evidence_manifest": str(evidence),
    "cleanup": "Retained the caller's existing donor-linked worktree and warm cache for publication. The lasting verification evidence is in tangent-log-gap-integration.",
}
result = attempt / "result.json"
sentinel = attempt / "completion.sentinel"
assert not result.exists() and not sentinel.exists()
payload = {"conclusion": conclusion, "log_ref": str(verification)}
publish(result, (json.dumps(payload, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode())
assert set(json.loads(result.read_bytes())) == {"conclusion", "log_ref"}
publish(sentinel, b"complete\n")
print(str(result))
print(str(sentinel))
