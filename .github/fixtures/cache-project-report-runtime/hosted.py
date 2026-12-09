"""Exercise each public Make entry on an installed host and a separate, aggregate-free checkout."""
from pathlib import Path
import hashlib, json, os, platform, shutil, subprocess, tarfile, tomllib

control = Path(__file__).resolve().parent
config = json.loads((control/"selection.json").read_bytes())
out = Path(os.environ["RUNNER_TEMP"]) / "cache-project-report-evidence"
out.mkdir()
mode = os.environ["SUBJECT"]
ref = config[mode]
profile = Path(config["profile"])
host = Path.cwd()
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(host), "MISE_CEILING_PATHS":str(host.parent),
                    "MISE_ACTIVATE_AGGRESSIVE":"1", "SCRIBE_DOTNET":shutil.which("dotnet"), "PYTHONDONTWRITEBYTECODE":"1"}
entries = {"direct":["make","filemap-conform"], "registered":["make","ci-unit","UNIT=filemap"]}

def git(*args):
    return subprocess.check_output(["git", *args])

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def save(name,data):
    (out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")

runtime_profile=Path(config["runtime_profile"])
def pin(content, runtime):
    git("checkout","-q","--detach",ref)
    profile.write_bytes(content)
    runtime_profile.write_bytes(runtime)
    git("add","--",str(profile),str(runtime_profile))
    if git("diff","--cached","--name-only"):
        git("-c","user.name=FILEMAP qualification","-c","user.email=qualification@invalid",
            "commit","-qm","Exercise the component rollback in the host profile")
    assert not git("status","--porcelain").strip()

def measure(label, error=None):
    result = {}
    for kind,argv in entries.items():
        call = subprocess.run(argv,env=env,capture_output=True,timeout=2400)
        log = {}
        for stream in ("stdout","stderr"):
            data = getattr(call,stream)
            (out/(label+"-"+kind+"."+stream)).write_bytes(data)
            log[stream] = sha(data)
        findings = [line.decode() for line in (call.stdout+b"\n"+call.stderr).splitlines() if line.startswith(b"FILEMAP-")]
        assert len(findings)==len(set(findings))
        result[kind] = dict(argv=argv,exit=call.returncode,findings=findings,**log)
        save(label,result)
        if error is not None:
            assert call.returncode and error in call.stderr+call.stdout,(label,call.stderr[-1000:])
            continue
        assert (call.returncode==2 and findings) or (call.returncode==0 and not findings),(label,kind,call.stdout[-1000:],call.stderr[-1000:])
    assert result["direct"]["findings"]==result["registered"]["findings"]
    assert result["direct"]["exit"]==result["registered"]["exit"]
    if mode=="retired":
        assert not any(Path(name).exists() for name in ("tools","Meta/tools-release.json"))
    else:
        assert json.loads(Path("Meta/tools-release.json").read_bytes()) == config["aggregate"]
    assert not git("status","--porcelain").strip()
    return result

git("update-ref","refs/remotes/origin/dev",config["base"])
assert git("rev-parse","HEAD","HEAD^{tree}").decode().splitlines()==[ref,config["trees"][ref]]
assert not Path("tools").exists()
old = git("show",config["base"]+":"+str(profile))
selected = profile.read_bytes()
no_binding = b"".join(l for l in selected.splitlines(keepends=True) if not l.startswith((config["key"]+" =").encode()))
assert [sha(b) for b in (old,selected,no_binding)]==[config[k] for k in ("original","selected","no_binding")]
if mode=="candidate":
    # Install the selected aggregate once, so all four stdout comparisons start from the same install state.
    setup=subprocess.run(["make","install-tools"],env=env,capture_output=True,timeout=2400)
    for stream in ("stdout","stderr"):
        (out/("initial-install."+stream)).write_bytes(getattr(setup,stream))
    assert setup.returncode==0 and ("Installed tools "+config["aggregate"]["version"]).encode() in setup.stdout.splitlines()
    archive=Path("build/tools-releases")/(config["aggregate"]["sha256"]+".tar.gz")
    assert sha(archive.read_bytes())==config["aggregate"]["sha256"]
old_runtime=git("show",config["base"]+":"+str(runtime_profile))
new_runtime=runtime_profile.read_bytes()
assert sha(old_runtime)==config["runtime_old"] and sha(new_runtime)==config["runtime_new"]
previous=measure("selected")
system,arch=platform.system(),platform.machine()
platform_name={("Darwin","arm64"):"macos-aarch64",("Linux","aarch64"):"linux-aarch64"}[(system,arch)]
issued=config["release"]["files"][platform_name]
binary=subprocess.check_output(["mise","-C",profile.parent,"which","trureturing-ci-check","--tool","http:trureturing-ci-check"],env=env,text=True).strip()
assert sha(Path(binary).read_bytes())==issued["binary_sha256"]
if mode=="retired":
    package=Path(subprocess.check_output(["mise","-C",runtime_profile.parent,"where","http:trureturing-compiled-judge-runtime"],env=env,text=True).strip())
    assert {p:sha((package/p).read_bytes()) for p in config["members"]}==config["members"]
    assert all((package/p).stat().st_mode&0o777==config["modes"][p] for p in config["members"])
    pin(old,new_runtime)
    measure("old-checker-new-runtime",b"expected the issued cache-ensure runtime")
    current_digest=config["digests"]["new"][0];wrong=config["digests"]["old"][0]
    pin(selected.replace(current_digest.encode(),wrong.encode()),new_runtime)
    measure("old-source-digest",b"cache-ensure workspace sources differ from their registered digest")
for label,checker,runtime in [("previous-checker",old,old_runtime),("withdrawn-binding",no_binding,new_runtime),("restored",selected,new_runtime)]:
    pin(checker,runtime);result=measure(label)
    for entry in entries:
        original=previous[entry]["findings"];trial=result[entry]["findings"]
        if label=="withdrawn-binding" and mode=="retired":
            added=[line for line in trial if line not in original]
            names=set(config["members"])
            assert added and all(line.startswith("FILEMAP-PATTERN-EMPTY ") and line.split(":")[0].removeprefix("FILEMAP-PATTERN-EMPTY ") in names for line in added),added
            assert [line for line in trial if line not in added]==original
        else:assert original==trial
assert git("rev-parse","HEAD","HEAD^{tree}").decode().splitlines()==[ref,config["trees"][ref]]
save("accepted",dict(mode=mode,head=ref,controller=os.environ["GITHUB_SHA"],tree=config["trees"][ref],system=system,arch=arch,binary_sha256=issued["binary_sha256"],members=config["members"],count=len(previous["direct"]["findings"]),aggregate_present=Path("Meta/tools-release.json").is_file()))
