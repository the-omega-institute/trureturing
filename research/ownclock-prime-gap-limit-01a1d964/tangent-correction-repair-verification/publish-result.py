import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

out = Path(__file__).resolve().parent
worktree = Path("/Users/macstudio/omega/trureturing-01a1d964")
attempt = Path("/Users/macstudio/.sshx/6b02f2f43e09f30a80c0d5cc/attempt-1")
assert Path.cwd() == worktree

def git(*args):
    return subprocess.check_output(["git", *args])

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def reference(path):
    return {"path": str(path), "sha256": digest(path)}

def read(path):
    return json.loads(path.read_bytes())

def atomically_write(name, data):
    path = attempt / name
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    temporary.replace(path)

verification_path = out / "verification.json"
verification = read(verification_path)
baseline = verification["baseline"]
assert git("rev-parse", "HEAD").decode().strip() == baseline
assert git("diff", "--cached", "--name-only") == b""
assert git("ls-files", "--others", "--exclude-standard") == b""
patched_paths = [Path(p) for p in verification["changed_paths"]]
assert git("diff", "--name-only", "-z", baseline, "--") == b"".join(
    str(path).encode() + b"\0" for path in patched_paths)

patch = out / "tangent-correction-repair.patch"
patch.write_bytes(git("diff", "--binary", "--full-index", baseline, "--"))
for name, options in (
    ("patch-forward", ["--cached", "--check", "--whitespace=error"]),
    ("patch-reverse", ["--reverse", "--check", "--whitespace=error"]),
):
    subprocess.run(["bash", str(out / "run-stage.sh"), name,
                    "git", "apply", *options, str(patch)], check=True)
sources = {}
for path in patched_paths:
    saved = out / "source" / path
    saved.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(path, saved)
    assert digest(path) == digest(saved)
    sources[str(path)] = reference(saved)

reviews = {}
for seat in ("architecture", "quality", "tests"):
    receipt = out.parent / f"tangent-correction-review-{seat}-terminal/result.json"
    data = read(receipt)["conclusion"]
    assert data["commit"] == baseline
    reviews[seat] = {**reference(receipt), "verdict": data["verdict"]}

commands = {p.stem: int(p.read_text()) for p in sorted((out / "logs").glob("*.exit"))}
assert all(commands[key] == 0 for key in ("final-verify", "patch-forward", "patch-reverse"))
manifest = out / "evidence.sha256"
manifest.write_text("".join(
    f"{digest(path)}  {path.relative_to(out)}\n"
    for path in sorted(out.rglob("*")) if path.is_file() and path != manifest
))
subprocess.run(["shasum", "-a", "256", "-c", manifest.name], cwd=out, check=True,
               stdout=subprocess.DEVNULL)
report_members = ("", ".sha256", ".provenance.json", ".input.attestation", ".materials.zip")
result = {
    "stage": "implementation",
    "verdict": "no-verdict-required",
    "status": "repaired_and_verified_locally",
    "pr": 33251,
    "baseline": baseline,
    "pr_base": verification["pr_base"],
    "worktree": str(worktree),
    "git_common_dir": "/Users/macstudio/omega/trureturing/.git",
    "review_receipts": reviews,
    "repairs": {
        "reuse": "Exposed the existing FixedLayerAggregate.exp_sub_one_bounds in place and used its upper-bound projection at the own-price estimate.",
        "blueprint": "Qualified attainment of both minima by 1 < H on sufficiently large prime prefixes and regenerated Markdown via make emit.",
        "freeze": "Rewrote the FixedLayerAggregate state record via ledger-align with the fresh scoped report.",
    },
    "theorem": verification["theorem"],
    "registration": verification["registration"],
    "verification": {
        "exit_codes": commands,
        "check_delta": verification["deltas"],
        "build_targets": verification["build_targets"],
        "direct_importers": verification["direct_importers"],
        "report_targets": verification["report_targets"],
        "report_modules": verification["report_modules"],
        "provenance_inputs_verified": verification["provenance_inputs_verified"],
        "actual_zero_laplace": verification["actual_zero_laplace"],
        "checked_frozen_pins": verification["checked_frozen_pins"],
        "visibility_migration": verification["visibility_migration"],
    },
    "artifacts": {
        "directory": str(out),
        "verification": reference(verification_path),
        "patch": reference(patch),
        "source": sources,
        "reports": {report.name + suffix: reference(Path(str(report) + suffix))
                    for report in (out / "current.report.json", out / "repair.report.json", out / "ledger.report.json")
                    for suffix in report_members},
        "sha256_manifest": reference(manifest),
    },
    "publication": {"commits": 0, "pushes": 0, "extra_worktrees": 0, "controller_owned": True},
}
envelope = {"conclusion": result, "log_ref": str(attempt / "worker.stdout.log")}
assert Path(envelope["log_ref"]).is_file()
assert not (attempt / "result.json").exists() and not (attempt / "completion.sentinel").exists()
atomically_write("result.json", (json.dumps(envelope, indent=2, ensure_ascii=False,
                                          allow_nan=False) + "\n").encode())
assert read(attempt / "result.json") == envelope
atomically_write("completion.sentinel", b"complete\n")
