"""Exercise each public Make entry on an installed host and a separate, aggregate-free checkout."""
from pathlib import Path
import hashlib, json, os, platform, shutil, subprocess, tarfile, tomllib

control = Path(__file__).resolve().parent
config = json.loads((control/"selection.json").read_bytes())
out = Path(os.environ["RUNNER_TEMP"]) / "inspector-planning-fixture-evidence"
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

def pin(content):
    git("checkout","-q","--detach",ref)
    profile.write_bytes(content)
    git("add","--",str(profile))
    if git("diff","--cached","--name-only"):
        git("-c","user.name=FILEMAP qualification","-c","user.email=qualification@invalid",
            "commit","-qm","Exercise the component rollback in the host profile")
    assert not git("status","--porcelain").strip()

legacy_diagnostic = "Meta/report-prepare-workspace/mise.toml: expected the issued report preparation workspace"

def measure(label, diagnostic=None):
    result = {}
    for kind,argv in entries.items():
        call = subprocess.run(argv,env=env,capture_output=True,timeout=2360)
        log = {}
        for stream in ("stdout","stderr"):
            data = getattr(call,stream)
            (out/(label+"-"+kind+"."+stream)).write_bytes(data)
            log[stream] = sha(data)
        findings = [line.decode() for line in (call.stdout+b"\n"+call.stderr).splitlines() if line.startswith(b"FILEMAP-")]
        assert len(findings)==len(set(findings))
        result[kind] = dict(argv=argv,exit=call.returncode,findings=findings,**log)
        save(label,result)
        if diagnostic:
            assert call.returncode==2 and not findings and diagnostic.encode() in call.stdout+call.stderr,(label,kind,call.stdout[-1000:],call.stderr[-1000:])
            result[kind]["diagnostic"]=diagnostic
            save(label,result)
            continue
        assert (call.returncode==2 and findings) or (call.returncode==0 and not findings),(label,kind,call.stdout[-1000:],call.stderr[-1000:])
    assert result["direct"]["findings"]==result["registered"]["findings"]
    assert result["direct"]["exit"]==result["registered"]["exit"]
    if mode=="retired":
        assert not any(Path(name).exists() for name in ("tools","Meta/tools-release.json"))
    else:
        assert json.loads(Path("Meta/tools-release.json").read_bytes()) == config["aggregate"]
        with tarfile.open(archive) as bundled:
            for name in config["members"]:
                member, = [m for m in bundled if m.name.removeprefix("./") == name]
                assert member.isfile() and member.mode == config["modes"][name]
                assert sha(Path(name).read_bytes()) == sha(bundled.extractfile(member).read())
    assert not git("status","--porcelain").strip()
    return result

git("update-ref","refs/remotes/origin/dev",config["base"])
assert git("rev-parse","HEAD","HEAD^{tree}").decode().splitlines()==[ref,config["trees"][ref]]
assert not Path("tools").exists()
old = git("show",config["base"]+":"+str(profile))
selected = profile.read_bytes()
no_binding = b"".join(l for l in selected.splitlines(keepends=True) if not l.startswith((config["key"]+" =").encode()))
assert old==no_binding
assert [sha(b) for b in (old,selected,no_binding)]==[config[k] for k in ("original","selected","no_binding")]
if mode=="candidate":
    # Install the selected aggregate once, so all four stdout comparisons start from the same install state.
    setup=subprocess.run(["make","install-tools"],env=env,capture_output=True,timeout=2360)
    for stream in ("stdout","stderr"):
        (out/("initial-install."+stream)).write_bytes(getattr(setup,stream))
    assert setup.returncode==0 and ("Installed tools "+config["aggregate"]["version"]).encode() in setup.stdout.splitlines()
    archive=Path("build/tools-releases")/(config["aggregate"]["sha256"]+".tar.gz")
    assert sha(archive.read_bytes())==config["aggregate"]["sha256"]
previous = measure("selected")
system = platform.system()
arch = platform.machine()
assert (system,arch) in (("Linux","aarch64"),("Darwin","arm64"))
def installed(release):
    binary = subprocess.check_output(["mise","-C",profile.parent,"which","trureturing-ci-check","--tool","http:trureturing-ci-check"],env=env,text=True).strip()
    issued = release["files"]["linux-aarch64" if system=="Linux" else "macos-aarch64"]
    assert sha(Path(binary).read_bytes())==issued["binary_sha256"]
    return issued["binary_sha256"]

selected_binary=installed(config["release"])
pin(config["legacy_profile"].encode())
legacy=measure("issued-90",legacy_diagnostic if mode=="retired" else None)
if mode=="candidate":
    for entry in entries:
        assert legacy[entry]["exit"]==0 and legacy[entry]["stdout"]==previous[entry]["stdout"]
legacy_binary=installed(config["legacy_release"])
pin(selected)
if mode=="retired":
    package = Path(subprocess.check_output(["mise","-C",str(host),"where","http:trureturing-compiled-judge-runtime"],env=env,text=True).strip())
    assert {name:sha((package/name).read_bytes()) for name in config["members"]} == config["members"]
    assert {name:(package/name).stat().st_mode & 0o777 for name in config["members"]} == config["modes"]
    selected_digest=tomllib.loads(selected.decode())["env"][config["key"]]
    wrong=config["partial_digest"]
    names=(package/"inspector-planning-files.txt").read_text().splitlines()
    declaration=json.loads((host/"Meta/ReportProducers/inspector-planning-sources.json").read_bytes())
    assert sha((package/"inspector-planning-files.txt").read_bytes())==declaration["manifest_sha256"]
    assert set(config["members"])<=set(names)
    def graph_digest(paths):
        return sha(b"".join(path.encode()+b"\0"+b"100644\0"+sha((package/path).read_bytes()).encode()+b"\n" for path in paths))
    assert graph_digest(names)==selected_digest==declaration["files_sha256"]
    assert graph_digest(names[:-1])==wrong
    assert wrong!=selected_digest and selected.count(selected_digest.encode())==1
    pin(selected.replace(selected_digest.encode(),wrong.encode()))
    rejected={}
    for entry,argv in entries.items():
        call=subprocess.run(argv,env=env,capture_output=True,timeout=2360)
        diagnostic=b"unexpected planning source digest or schema"
        assert call.returncode and diagnostic in call.stdout+call.stderr,(entry,call.returncode,call.stdout[-1000:],call.stderr[-1000:])
        rejected[entry]=dict(exit=call.returncode,argv=argv)
        for stream in ("stdout","stderr"):
            data=getattr(call,stream)
            (out/("partial-binding-"+entry+"."+stream)).write_bytes(data)
            rejected[entry][stream]=sha(data)
    save("partial-binding",rejected)
for label,content in (("withdrawn-binding",no_binding),("restored",selected)):
    pin(content)
    result = measure(label)
    for entry in entries:
        current = previous[entry]
        trial = result[entry]
        lines = trial["findings"]
        if label=="restored":
            assert trial["stdout"]==current["stdout"] and trial["exit"]==current["exit"],(mode,label,entry)
        elif mode=="retired":
            additions = [line for line in lines if line not in current["findings"]]
            expected = ["FILEMAP-PATTERN-EMPTY "+name+": non-run-local FILEMAP pattern matches no tracked repository path" for name in config["patterns"]]
            assert sorted(additions)==sorted(expected) and [line for line in lines if line not in additions]==current["findings"],(label,entry,additions)
        else:
            assert trial["stdout"]==current["stdout"] and trial["exit"]==current["exit"]
assert git("rev-parse","HEAD","HEAD^{tree}").decode().splitlines()==[ref,config["trees"][ref]]
save("accepted",dict(mode=mode,head=ref,controller=os.environ["GITHUB_SHA"],tree=config["trees"][ref],
    system=system,arch=arch,binary_sha256=selected_binary,legacy_binary_sha256=legacy_binary,members=config["members"],
    count=len(previous["direct"]["findings"]),aggregate_present=Path("Meta/tools-release.json").is_file()))
