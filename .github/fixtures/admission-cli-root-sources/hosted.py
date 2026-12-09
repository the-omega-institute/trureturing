"""Exercise the CLI root source registration and its issued catalog consumer through both host Make targets."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tarfile
import tomllib

config = json.loads((Path(__file__).with_name("selection.json")).read_bytes())
registry = Path("Meta/FILEMAP.toml")
root = Path.cwd()
mode = os.environ["SUBJECT"]
out = Path(os.environ["RUNNER_TEMP"]) / "cli-root-evidence"
out.mkdir()
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root.parent),
                        MISE_ACTIVATE_AGGRESSIVE="1", SCRIBE_DOTNET=shutil.which("dotnet"))
commands = {"direct":["make", "filemap-conform"], "registered":["make", "ci-unit", "UNIT=filemap"]}
states = {}

def git(*args):
    return subprocess.check_output(["git", *args])

def measure(phase):
    assert not git("status","--porcelain")
    results = {}
    for name, command in commands.items():
        run = subprocess.run(command,env=env,capture_output=True,timeout=2400)
        for stream in ("stdout","stderr"):
            (out / f"{phase}-{name}.{stream}").write_bytes(getattr(run,stream))
        findings = sorted(line.decode() for line in (run.stdout+b"\n"+run.stderr).splitlines() if line.startswith(b"FILEMAP-"))
        assert len(findings) == len(set(findings))
        assert (run.returncode == 2 and findings) or (run.returncode == 0 and not findings)
        results[name] = dict(exit=run.returncode,findings=findings)
    assert results["direct"] == results["registered"]
    assert not git("status","--porcelain")
    if mode == "retired":
        assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
        assert not list(Path("build/tools-releases").glob("*.tar.gz"))
    states[phase] = dict(tree=git("rev-parse","HEAD^{tree}").decode().strip(),results=results)
    return set(results["direct"]["findings"])

def reset(ref):
    git("checkout","-q","--detach",ref)

pattern = config["pattern"]
catalog = Path("Golden/gate-authority-roots.toml")
archive_members = config["sources"]
admission_profile = Path("Meta/current-admission/mise.toml")
architecture = "macos-arm64" if platform.system() == "Darwin" else "linux-arm64"
issued = config["release"]["platforms"][architecture]
profile = tomllib.loads(admission_profile.read_text())["tools"]["http:trureturing-admission"]
assert profile["version"] == config["release"]["version"]
assert profile["platforms"][architecture]["checksum"] == issued["archive"]
assert platform.machine() in ("arm64","aarch64")
mise = ["mise","-q","-C","Meta/current-admission","exec","http:trureturing-admission","--"]
executable = Path(subprocess.check_output([*mise,"/usr/bin/which","trureturing-admission"],env=env,text=True).strip()).resolve()
for filename, field in (("StrataLint.dll","assembly"),("StrataLint.pdb","pdb")):
    with (executable.parent/"managed"/filename).open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==issued[field]

def change(path,before,after):
    data=path.read_bytes()
    assert data.count(before)==1
    path.write_bytes(data.replace(before,after))
    git("add","--",str(path))
    git("-c","user.name=Qualification","-c","user.email=qualification@invalid","commit","-qm","Exercise the registered GateAuthority inputs")

def run_authority(phase,code,expected):
    result = subprocess.run([*mise,"/usr/bin/env","-C",root,"trureturing-admission","gate-authority","--check"],capture_output=True,env=env)
    (out/(phase+"-admission.stdout")).write_bytes(result.stdout)
    (out/(phase+"-admission.stderr")).write_bytes(result.stderr)
    assert result.returncode==code and expected in (result.stderr if code else result.stdout).decode(), (phase,result)
    return dict(exit=result.returncode,stdout=result.stdout.decode(),stderr=result.stderr.decode())

git("update-ref","refs/remotes/origin/dev",config["base"])
catalog_rule, = [r for r in tomllib.loads(registry.read_text())["files"] if r["pattern"]==str(catalog)]
assert catalog_rule["consumed_by"]==["GateAuthorityRootCatalogLoader"] and catalog_rule["verified_by"]==["trureturing-admission"]
for path, digest in config["inputs"].items():
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest,path
# Exercise each real root through the PE entry point with its own input withdrawn.
def exercise_catalog_roots():
    import tempfile
    roots=tomllib.loads(catalog.read_text())["roots"]
    original=catalog.read_bytes()
    assert len(roots)==6
    checked={}
    with tempfile.TemporaryDirectory(dir=out.parent) as temporary:
        checkout=Path(temporary)
        subprocess.run(["git","init","-q",checkout],check=True)
        for path,digest in config["inputs"].items():
            blob=Path(path).read_bytes()
            assert hashlib.sha256(blob).hexdigest()==digest
            dest=checkout/path
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(blob)
        for index,row in enumerate(roots):
            before=(f'root_id = "{row["root_id"]}"\nentrypoint = "{row["entrypoint"]}"').encode()
            absent=f"absent-root-{index}"
            assert original.count(before)==1
            after=before.replace(('entrypoint = "'+row["entrypoint"]+'"').encode(),('entrypoint = "'+absent+'"').encode())
            (checkout/catalog).write_bytes(original.replace(before,after))
            called=subprocess.run([executable,"gate-authority","--check"],cwd=checkout,env=env,capture_output=True,text=True)
            expected=f"GATE_AUTHORITY_STALE root={row['root_id']} entrypoint={absent} is missing"
            assert called.returncode==1 and called.stdout=="" and called.stderr.strip()==expected
            checked[row["root_id"]]=dict(entrypoint=row["entrypoint"],exit=called.returncode,stderr=called.stderr)
        (checkout/catalog).write_bytes(original)
        result=subprocess.run([executable,"gate-authority","--check"],cwd=checkout,env=env,capture_output=True,text=True)
        assert result.returncode==0 and result.stdout==config["issued_stdout"]
    return checked

catalog_roots=exercise_catalog_roots()
good=config["issued_stdout"]
authority={}
if mode=="candidate":
    assert git("rev-parse","HEAD").decode().strip()==config["base"]
    subprocess.run(["make","install-tools"],env=env,check=True)
    pin=json.loads(Path("Meta/tools-release.json").read_bytes())
    assert pin==config["pin"]
    archive=Path("build/tools-releases")/(pin["sha256"]+".tar.gz")
    with archive.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==pin["sha256"]
    with tarfile.open(archive) as bundle:
        members={m.name.removeprefix("./"):m for m in bundle if m.isfile() and m.name.removeprefix("./").rsplit("/",1)[0]=="tools/StrataLint.Cli" and m.name.endswith(".cs")}
        assert set(members)==set(archive_members)
        for path, meta in members.items():
            content=bundle.extractfile(meta).read()
            assert content==Path(path).read_bytes() and hashlib.sha256(content).hexdigest()==archive_members[path]
    authority["historical"]=run_authority("historical",0,good)
    baseline=measure("historical")
    assert not baseline
    line,=[line for line in registry.read_bytes().splitlines(keepends=True) if f'pattern = "{pattern}"'.encode() in line]
    change(registry,line,b"")
    mismatch=measure("withdrawn-declaration")
    expected={f"FILEMAP-UNCLASSIFIED {path}: tracked repository file matches no FILEMAP pattern" for path in archive_members}
    assert expected <= mismatch,(expected,mismatch)
    reset(config["base"])
    assert measure("restored")==baseline
    authority["restored"]=run_authority("restored",0,good)
else:
    assert mode=="retired"
    assert git("rev-parse","HEAD").decode().strip()==config["selected"]
    authority["selected"]=run_authority("selected",0,good)
    selected=measure("selected")
    assert all(pattern not in f and str(catalog) not in f for f in selected)
    reset(config["retired"])
    empty=f"FILEMAP-PATTERN-EMPTY {pattern}: non-run-local FILEMAP pattern matches no tracked repository path"
    assert measure("rollback")==selected|{empty}
    for state, before, after, code, diagnostic in [
        ("invalid-catalog",b'gate-authority-roots-v1',b'gate-authority-roots-invalid',2,"GATE_AUTHORITY_INVALID gate authority root catalog identity is invalid"),
        ("missing-entrypoint",b'entrypoint = "Meta/local-gate/mise.toml"',b'entrypoint = "Meta/local-gate/absent-entrypoint.toml"',1,
         "GATE_AUTHORITY_STALE root=local-gate/trureturing-ci-check entrypoint=Meta/local-gate/absent-entrypoint.toml is missing")]:
        reset(config["selected"])
        change(catalog,before,after)
        authority[state]=run_authority(state,code,diagnostic)
        findings=measure(state)
        assert selected<=findings
        assert any(f.startswith("FILEMAP-GATE-AUTHORITY "+str(catalog)+":") and diagnostic in f for f in findings)
        assert any(f.startswith("FILEMAP-ACTOR-DANGLING "+str(catalog)+":") and "GateAuthorityRootCatalogLoader" in f for f in findings)
    reset(config["selected"])
    authority["restored"]=run_authority("restored",0,good)
    assert measure("restored")==selected
(out/"verified.json").write_text(json.dumps(dict(config=config,mode=mode,states=states,authority=authority,catalog_roots=catalog_roots,
    system=platform.system(),machine=platform.machine(),controller=os.environ["GITHUB_SHA"]),indent=2)+"\n")
