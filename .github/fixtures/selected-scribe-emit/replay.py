"""Exercise selected Markdown emission through the project's public Make target."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

directory = Path(os.environ["RUNNER_TEMP"]) / "emit-replay"
directory.mkdir(exist_ok=True)
base = os.environ["EMIT_HOST_BASE"]
candidate = os.environ["EMIT_HOST_CANDIDATE"]
source = Path("Blueprint/D5/S3/Arith/Additive/HooshmandQuestion332.scribe.cs")
markdown = source.with_suffix("").with_suffix(".md")
pin = Path("Meta/scribe-emit/mise.toml")
manifest = directory / "paths.nul"
report = Path(".lake/build/stratalint/scoped-lean-report.json")
expected_digest = "5fd4ab23226672ffa0c94d960aed3959ab5963074348f258777536fa4882aeff"

def git(*args):
    return subprocess.check_output(["git", *args])

def digest(content):
    return hashlib.sha256(content).hexdigest()

def select():
    assert git("rev-parse", "HEAD").decode().strip() == candidate
    assert git("rev-parse", "HEAD^").decode().strip() == base
    assert set(git("diff", "--name-only", base, candidate).decode().splitlines()) == {"Makefile", str(pin)}
    subprocess.run(["make", "-C", "tools", "dotnet", "DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj"],check=True)
    manifest.write_bytes(os.fsencode(source) + b"\0")
    plan = directory / "scope.json"
    selector = ["python3", "tools/scripts/workflow/ci_pr_lean.py", manifest]
    subprocess.run([*selector, "--base", base, "--write-plan", plan], check=True)
    selection = json.loads(plan.read_bytes())
    assert selection["targets"] and str(source) in selection["paths"]
    with (directory / "cache-targets.txt").open("wb") as target_file:
        subprocess.run([*selector, "--cache-targets", "--read-plan", plan],check=True,stdout=target_file)

def exercise():
    baseline = git("show", base + ":" + str(markdown))
    assert len(baseline) == 3774 and digest(baseline) == expected_digest
    assert git("show", candidate + ":" + str(markdown)) == baseline
    sdk = str(Path(shutil.which("dotnet")).resolve(strict=True))
    records = []
    for mode,revision in [("original",base),("candidate",candidate),("rollback-scribe",candidate)]:
        subprocess.run(["git","switch","--detach",revision],check=True)
        if mode=="rollback-scribe":
            pin.write_bytes(git("show",base+":"+str(pin)))
        if mode=="candidate":
            # The installer only manages the ignored distribution. Start the positive
            # candidate with the declared lock but no extracted tools or archive.
            old = Path(os.environ["RUNNER_TEMP"]) / "previous-emit-installation"
            old.mkdir()
            for path in [Path("tools"), Path("build/tools-releases")]:
                if path.exists():
                    path.rename(old/path.name)
            assert Path("Meta/tools-release.json").is_file() and not Path("tools").exists()
        before = b"<!-- historical emitter regeneration fixture -->\n"+baseline
        markdown.write_bytes(before)
        # A success must recreate both a nonempty scoped report and the expected file.
        for suffix in ("",".sha256",".input.attestation",".provenance.json",".materials.zip"):
            Path(str(report)+suffix).unlink(missing_ok=True)
        try:
            stdout = directory/(mode+".stdout")
            stderr = directory/(mode+".stderr")
            with stdout.open("wb") as out,stderr.open("wb") as err:
                result=subprocess.run(["make","--trace","emit","PATHS="+str(manifest)],env=dict(os.environ,SCRIBE_DOTNET=sdk),stdout=out,stderr=err)
            generated=markdown.read_bytes()
            (directory/(mode+".md")).write_bytes(generated)
            record=dict(mode=mode,commit=revision,emitter=digest(pin.read_bytes()),exit=result.returncode,input=digest(before),bytes=len(generated),sha256=digest(generated),report_bytes=report.stat().st_size if report.is_file() else 0,installed=Path("tools/.release-sha256").is_file())
            records.append(record)
            (directory/"results.json").write_text(json.dumps(records,indent=2)+"\n")
            print(json.dumps(record),flush=True)
            if result.returncode:
                print(stdout.read_text(errors="replace")[-1800:],stderr.read_text(errors="replace")[-2200:],flush=True)
            assert result.returncode == 0 and generated==baseline and record["report_bytes"]>0 and record["installed"],record
            if mode=="candidate":
                trace=stdout.read_text(errors="replace")
                first_scribe=trace.index("trureturing-scribe emit")
                first_install=trace.index("python3 -I -B .github/scripts/install-tools.py")
                assert first_scribe < first_install,(first_scribe,first_install)
        finally:
            markdown.write_bytes(baseline)
            pin.write_bytes(git("show",revision+":"+str(pin)))
    assert records[0]["emitter"]==records[2]["emitter"]!=records[1]["emitter"]
    assert not git("status","--porcelain").strip()
if sys.argv[1]=="select":
    select()
elif sys.argv[1]=="exercise":
    exercise()
else:
    raise SystemExit(2)
