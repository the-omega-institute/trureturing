#!/usr/bin/env python3
"""Replay the actual Bash blocks in the fixed checkouts and record Lean artifacts."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import tempfile
import tomllib

SKILL = "skills/formal-thinking-and-answer/SKILL.md"
PIN = "Meta/lean-build-workspace/mise.toml"
AGGREGATE = "Meta/tools-release.json"
RUNTIME = "http:trureturing-compiled-judge-runtime"
TARGET = "D5.S0.Asymptotics.GeometricScaleRigidity"
REG = f"Reg.{TARGET}"
EXTRA = "D5.S0.Asymptotics.PoissonWeightDecay"
EXTRA_REG = "Reg.Support.DependentFamily"
MISSING = "Reg.D5.MissingFormalAnswerProbe"
EMPTY_MESSAGE = "Select at least one Lean module."
REVISIONS = ("base", "head", "retired", "rollback")
CASES = {
    "pair": ([TARGET], [REG]),
    "multiple": ([TARGET, EXTRA], [REG, EXTRA_REG]),
    "root-only": ([TARGET], []),
    "reg-only": ([], [REG]),
    "empty": ([], []),
    "bad-reg": ([TARGET], [MISSING]),
}


def entry(doc):
    section = doc.split("\n## Compilation scope\n", 1)[1].split("\n## ", 1)[0]
    block, = [block for block in re.findall(r"```(?:bash|sh)\n(.*?)\n```", section, re.S)
              if "answer_modules[" in block and "reg_modules[" in block]
    return block


def bash_input(block, case):
    root, reg = CASES[case]
    return (f"answer_modules=({shlex.join(root)})\n"
            f"reg_modules=({shlex.join(reg)})\n{block}\n")


def probe(block, case, historical=False, temp_root=None):
    """Record exactly what the documentation passes to Make or the old wrapper."""
    with tempfile.TemporaryDirectory(prefix="answer-argv-", dir=temp_root) as temp:
        folder = Path(temp)
        script = folder / ("tools/scripts/worktree/lean-cache-run.sh" if historical else "make")
        script.parent.mkdir(parents=True, exist_ok=True)
        script.write_text('''#!/bin/bash
printf '%s\\0' "$@" > "$ANSWER_ARGV_LOG"
''')
        script.chmod(0o755)
        args_file = folder / "argv"
        env = os.environ | {
            "PATH": f"{folder}{os.pathsep}{os.environ['PATH']}",
            "ANSWER_ARGV_LOG": str(args_file),
            "FULL_BUILD": "1",
            "LEAN_TARGETS": "D5.StaleAmbientTarget",
        }
        result = subprocess.run(
            ["/bin/bash", "-e" if historical else "-eu", "-c", bash_input(block, case)],
            cwd=folder, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        args = args_file.read_bytes().decode().split("\0")[:-1] if args_file.exists() else None
        targets = [target for group in CASES[case] for target in group]
        if historical:
            assert (result.returncode, args) == (0, ["--build", *targets]), result
        elif not targets:
            assert args is None and result.returncode == 2 and result.stderr.strip() == EMPTY_MESSAGE, result
        else:
            assert (result.returncode, args) == (0, ["lean", "LEAN_TARGETS=" + " ".join(targets)]), result
    return dict(exit=result.returncode, argv=args, stderr=result.stderr)


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def checksum(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def archive_state():
    return {
        "pin": Path(AGGREGATE).exists(),
        "stamp": Path("tools/.release-sha256").exists(),
        "archives": sorted(p.name for p in Path("build/tools-releases").glob("*.tar.gz")),
    }


def product(target):
    library = "reg/lib/lean" if target.startswith("Reg.") else "lib/lean"
    return Path(".lake/build", library, target.replace(".", "/") + ".olean")


def verify_outputs(targets):
    products = {}
    for target in targets:
        cmd = ["lake"]
        if target.startswith("Reg."):
            cmd += ["-d", "Reg"]
        subprocess.run([*cmd, "--no-build", "build", target], check=True, stdout=subprocess.DEVNULL)
        products[target] = checksum(product(target))
    return products


def runtime():
    return tomllib.loads(Path(PIN).read_text())["tools"][RUNTIME]["version"]


def main():
    out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
    out.mkdir(exist_ok=True)
    revs = {key: os.environ[f"HOST_{key.upper()}"] for key in REVISIONS}
    assert git("diff", "--name-only", revs["base"], revs["head"]) == SKILL
    assert git("diff", "--name-status", revs["head"], revs["retired"]) == f"D\t{AGGREGATE}"
    assert git("diff", "--name-only", revs["retired"], revs["rollback"]) == PIN

    blocks, rows, probes = {}, {}, {}
    absent = dict(pin=False, stamp=False, archives=[])

    def checkout(key):
        git("switch", "--quiet", "--detach", revs[key])
        assert git("rev-parse", "HEAD") == revs[key] and not git("status", "--porcelain")
        block = entry(Path(SKILL).read_text())
        assert block == entry(git("show", f"{revs[key]}:{SKILL}"))
        blocks[key] = block
        probes[key] = {case: probe(block, case, historical=key == "base") for case in CASES}
        return block

    def run(label, checkout_key, block_key, case, expected, targets=(), error=None):
        assert git("rev-parse", "HEAD") == revs[checkout_key]
        block = blocks[block_key]
        source = bash_input(block, case)
        for target in ({TARGET, REG} | set(targets)) if targets else ():
            product(target).unlink(missing_ok=True)
        (out / f"{label}.sh").write_text(source)
        log = out / f"{label}.log"
        env = os.environ | {"FULL_BUILD": "0"}
        with log.open("wb") as stream:
            process = subprocess.run(["/bin/bash", "-e" if block_key == "base" else "-eu", "-c", source],
                                     env=env, stdout=stream, stderr=subprocess.STDOUT)
        row = dict(checkout=revs[checkout_key], block=block_key, case=case, exit=process.returncode,
                   aggregate=archive_state(), runtime=runtime(), sha256={})
        print(label, process.returncode, flush=True)
        assert (process.returncode == expected if expected is not None else process.returncode > 0), row
        if error:
            assert error in log.read_text(errors="replace"), log
            row["diagnostic"] = error
        if targets:
            row["sha256"] = verify_outputs(targets)
        rows[label] = row

    pair = (TARGET, REG)
    blocks["base"] = entry(git("show", f"{revs['base']}:{SKILL}"))
    checkout("retired")
    assert archive_state() == absent and not Path("tools/scripts/worktree/lean-cache-run.sh").exists()
    run("retired-direct", "retired", "base", "pair", 127, error="lean-cache-run.sh")
    run("retired-pair", "retired", "retired", "pair", 0, pair)
    run("retired-root-only", "retired", "retired", "root-only", 0, (TARGET,))
    assert not product(REG).exists(), "root-only build regenerated the registration"
    run("retired-reg-only", "retired", "retired", "reg-only", 0, (REG,))
    run("retired-empty", "retired", "retired", "empty", 2, error=EMPTY_MESSAGE)
    run("retired-bad-reg", "retired", "retired", "bad-reg", None, error=MISSING)
    assert archive_state() == absent

    checkout("rollback")
    # Remove the same pair before testing the old runtime, as for each positive build.
    for target in pair:
        product(target).unlink(missing_ok=True)
    run("rollback-pair", "rollback", "rollback", "pair", None, error="Meta/lake-build-plan/mise.toml")
    assert archive_state() == absent
    checkout("retired")
    run("recovery-pair", "retired", "retired", "pair", 0, pair)
    assert archive_state() == absent

    checkout("base")
    subprocess.run(["make", "install-tools"], check=True)
    historical_pin = json.loads(Path(AGGREGATE).read_text())
    archive = Path("build/tools-releases", historical_pin["sha256"] + ".tar.gz")
    assert checksum(archive) == historical_pin["sha256"]
    assert Path("tools/.release-sha256").read_text().split()[0] == historical_pin["sha256"]
    run("historical-direct", "base", "base", "pair", 0, pair)
    run("historical-bad-reg", "base", "base", "bad-reg", None, error=MISSING)

    checkout("head")
    run("candidate-pair", "head", "head", "pair", 0, pair)
    run("candidate-multiple", "head", "head", "multiple", 0, (TARGET, EXTRA, REG, EXTRA_REG))
    run("candidate-bad-reg", "head", "head", "bad-reg", None, error=MISSING)
    run("candidate-empty", "head", "head", "empty", 2, error=EMPTY_MESSAGE)
    assert blocks["head"] == blocks["retired"] == blocks["rollback"]
    reference = rows["candidate-pair"]["sha256"]
    for name in ("historical-direct", "retired-pair", "recovery-pair", "candidate-multiple",
                 "retired-root-only", "retired-reg-only"):
        assert all(reference.get(target, digest) == digest for target, digest in rows[name]["sha256"].items()), name

    receipt = dict(**revs, platform=platform.system(), machine=platform.machine(), historical_pin=historical_pin,
                   bash=subprocess.check_output(["/bin/bash", "--version"], text=True).splitlines()[0],
                   blocks={key: hashlib.sha256(block.encode()).hexdigest() for key, block in blocks.items()},
                   probes=probes, rows=rows)
    part = out / "results.json.tmp"
    part.write_text(json.dumps(receipt, indent=2) + "\n")
    part.replace(out / "results.json")


if __name__ == "__main__":
    main()
