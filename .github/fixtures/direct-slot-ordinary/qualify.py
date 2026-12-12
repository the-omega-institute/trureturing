"""Run direct Lean probes using the instruction emitted by the installed mirror brief generator."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shlex
import shutil
import subprocess
import sys

host, previous, fixtures, out = [Path(v).resolve() for v in sys.argv[1:]]
out.mkdir(exist_ok=True, parents=True)
spec = json.loads((fixtures / "binding.json").read_bytes())
profile = Path("Meta/direct-lean-slot/mise.toml")
aggregate = Path("Meta/tools-release.json")
template = Path(spec["template"])
generator = template.parents[1] / "gen_stage_briefs.py"
module = spec["subject"]["module"]
names = ("DATA", "CACHE", "STATE", "CONFIG")


def digest(path):
    with path.open("rb") as stream:
        import hashlib
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(stage, name, argv, cwd, env, expected=0):
    folder = out / stage
    folder.mkdir(exist_ok=True)
    stdout, stderr = [folder/(name + suffix) for suffix in (".stdout", ".stderr")]
    with stdout.open("wb") as so, stderr.open("wb") as se:
        result = subprocess.run(argv, cwd=cwd, env=env, stdout=so, stderr=se, timeout=2400)
    assert result.returncode == expected, (name, result.returncode, stderr.read_bytes()[-2200:], stdout.read_bytes()[-1000:])
    return stdout


def settings(stage):
    return os.environ | {"MISE_TRUSTED_CONFIG_PATHS": os.pathsep.join([str(host), str(previous)]),
                         "MISE_CEILING_PATHS": str(host.parent), "MISE_ACTIVATE_AGGRESSIVE": "1",
                         "PYTHONDONTWRITEBYTECODE": "1"} | {
        "MISE_"+key+"_DIR":str(scratch/"mise"/stage/key) for key in names}


def install(stage, folder, pin, asset, hashes):
    assert json.loads((folder/aggregate).read_bytes()) == pin and not (folder/"tools").exists()
    archive = scratch/(stage + ".tar.gz")
    with archive.open("wb") as dest:
        subprocess.run(["gh", "api", "--allow-escape-sequences", "-H", "Accept: application/octet-stream",
                        "repos/the-omega-institute/trureturing-tools/releases/assets/"+str(asset)], stdout=dest, check=True)
    assert digest(archive) == pin["sha256"]
    run(stage, "install", [sys.executable, "-I", "-B", folder/".github/scripts/install-tools.py", "--archive", archive], folder, settings("setup"))
    assert (folder/"tools/.release-sha256").read_text().strip() == pin["sha256"]
    assert all(digest(folder/path) == expected for path, expected in hashes.items())


def render(stage, folder):
    work = scratch/stage
    briefs = work/"briefs"
    briefs.mkdir(parents=True)
    shutil.copyfile(folder/template.with_name("impl-base-brief.md"), briefs/"impl-op-w1-polettini.md")
    run(stage, "brief", [sys.executable, "-B", folder/generator, work, "polettini", folder, "mirror-check",
                         module.replace(".", "/")], folder, settings("setup"))
    generated = briefs/"mirror-check-polettini.md"
    data = generated.read_text()
    assert module.replace(".", "/") in data and str(folder) in data
    assert spec["old"] in data and (spec["new"] in data) == (folder == host)
    shutil.copyfile(generated, out/stage/"mirror-check.md")
    return data


def run_brief(stage, folder, data):
    selected = (folder/profile).is_file()
    prefix = spec["new"] if selected else spec["old"]
    assert "`"+prefix+"`" in data
    if prefix == spec["new"]:
        assert "`"+str(profile)+"` exists" in data
    args = [str(folder) if word == "$PWD" else word for word in shlex.split(prefix)]
    env = settings(stage)
    answer = {}
    for case, rc in (("proof", 0), ("bad-term", 1)):
        result = run(stage, case, [*args, "lake", "env", "lean", scratch/(case+".lean")], folder, env, rc)
        if case == "proof":
            assert module+".result" in result.read_text() and "propext" in result.read_text()
        else:
            assert "error:" in result.read_text()
        answer[case] = digest(result)
    if selected:
        binary = Path(run(stage, "binary", ["mise", "-C", str((folder/profile).parent), "which",
            "--tool", "http:trureturing-lean-direct", "trureturing-lean-direct"], folder, env).read_text().strip())
        binaries[stage] = digest(binary)
        assert binaries[stage] in spec["release"]["files"].values()
        if stage == "ordinary":
            run(stage,"mixed",[sys.executable,"-B",fixtures/"mixed.py",
                previous/"tools/scripts/agent/lean-exclusive.sh",binary],folder,env)
    return answer

with TemporaryDirectory(prefix="direct Lean mirror ") as tmp:
    scratch=Path(tmp)
    for folder, expected in ((host,spec["head"]),(previous,spec["base"])):
        assert subprocess.check_output(["git","-C",folder,"rev-parse","HEAD"],text=True).strip()==expected
        assert digest(folder/(module.replace(".","/")+".lean"))==spec["subject"]["source"]
    install("original",previous,spec["previous"],spec["old_asset"],spec["old_sources"])
    install("ordinary",host,spec["selected"],spec["new_asset"],spec["new_sources"])
    assert digest(host/profile)==spec["profile"]
    brief_before=render("original",previous)
    brief_after=render("ordinary",host)
    raw=(host/profile).read_bytes()
    (scratch/"proof.lean").write_text(f"import {module}\n#check {module}.result\n#print axioms {module}.result\n")
    (scratch/"bad-term.lean").write_text(f"import {module}\nexample : False := True.intro\n")
    states, binaries={},{}
    # Preserve the absolute probe path across all states for the source diagnostic.
    # Reuse downloaded compiler dependencies only where the two pinned manifests match.
    assert all((previous/p).read_bytes()==(host/p).read_bytes() for p in ("lake-manifest.json","lean-toolchain"))
    setup=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":os.pathsep.join([str(host),str(previous)])}
    prepared=host/".lake/packages"
    if prepared.is_dir() and not (previous/".lake/packages").exists():
        (previous/".lake").mkdir(exist_ok=True)
        (previous/".lake/packages").symlink_to(prepared, target_is_directory=True)
    for folder,stage in ((previous,"original"),(host,"ordinary")):
        run(stage,"mathlib",["lake","exe","cache","get",*spec["subject"]["imports"]],folder,setup)
        run(stage,"compile",["lake","build",module],folder,setup)
    version_absent=not (previous/profile).exists()
    assert version_absent
    states["original"]=run_brief("original",previous,brief_before)
    states["ordinary"]=run_brief("ordinary",host,brief_after)
    (host/profile).unlink()
    states["withdrawn"]=run_brief("withdrawn",host,render("withdrawn",host))
    (host/profile).write_bytes(raw)
    states["restored"]=run_brief("restored",host,render("restored",host))
    (host/aggregate).unlink()
    (host/"tools").rename(scratch/"retired-tools")
    assert not (host/"tools").exists() and not (host/aggregate).exists()
    states["independent"]=run_brief("independent",host,brief_after)
    assert all(row==states["original"] for row in states.values())
    (out/"accepted.json").write_text(json.dumps(dict(head=spec["head"],subject=spec["subject"]["source"],
        states=states,binaries=binaries),indent=2)+"\n")
