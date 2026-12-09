"""Exercise each public Make entry on an installed host and a separate, aggregate-free checkout."""
from pathlib import Path
import hashlib, json, os, platform, shutil, subprocess, tarfile, tomllib

control = Path(__file__).resolve().parent
config = json.loads((control/"selection.json").read_bytes())
out = Path(os.environ["RUNNER_TEMP"]) / "admission-source-prerequisite-evidence"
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

def pin(content, admission_content):
    git("checkout","-q","--detach",ref)
    profile.write_bytes(content)
    admission.write_bytes(admission_content)
    git("add","--",str(profile),str(admission))
    if git("diff","--cached","--name-only"):
        git("-c","user.name=FILEMAP qualification","-c","user.email=qualification@invalid",
            "commit","-qm","Exercise the component rollback in the host profile")
    assert not git("status","--porcelain").strip()

def measure(label):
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
admission = Path(config["admission"])
bound = admission.read_bytes()
no_binding = b"".join(l for l in bound.splitlines(keepends=True) if not l.startswith((config["key"]+" =").encode()))
assert [sha(b) for b in (old,selected,bound,no_binding)]==[config[k] for k in ("original","selected","installed","no_binding")]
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
binary = subprocess.check_output(["mise","-C",profile.parent,"which","trureturing-ci-check","--tool","http:trureturing-ci-check"],env=env,text=True).strip()
issued = config["release"]["files"]["linux-aarch64" if system=="Linux" else "macos-aarch64"]
assert sha(Path(binary).read_bytes())==issued["binary_sha256"]
if os.environ.get("SINGLE_ADMISSION_ROLLBACK") == "1":
    tool = "http:trureturing-admission"
    prior = git("show", config["base"] + ":" + str(admission))
    earlier = tomllib.loads(prior.decode())
    later = tomllib.loads(bound.decode())
    old_tool = earlier["tools"].pop(tool)
    new_tool = later["tools"].pop(tool)
    name, = config["members"]
    assert later["vars"].pop(config["key"]) == config["members"][name]
    assert earlier == later and old_tool["version"] != new_tool["version"]
    records = {}
    for label, contents, pin_state in (("admission-rollback", prior, old_tool),
                                       ("admission-restored", bound, new_tool)):
        pin(selected, contents)
        subprocess.run(["mise", "-C", admission.parent, "install", tool], env=env, check=True)
        installed_dir = Path(subprocess.check_output(
            ["mise", "-C", admission.parent, "where", tool], env=env, text=True).strip())
        assert installed_dir.name == pin_state["version"]
        member = installed_dir / "sources" / name
        if label == "admission-rollback":
            assert not member.exists()
        else:
            assert sha(member.read_bytes()) == config["members"][name]
        result = measure(label)
        assert profile.read_bytes() == selected
        assert sha(Path(binary).read_bytes()) == issued["binary_sha256"]
        for entry in entries:
            reference = previous[entry]
            actual = result[entry]
            if label == "admission-rollback" and mode == "retired":
                diagnostic = "FILEMAP-PATTERN-EMPTY " + name + ": non-run-local FILEMAP pattern matches no tracked repository path"
                assert set(actual["findings"])-set(reference["findings"]) == {diagnostic}
                assert [line for line in actual["findings"] if line != diagnostic] == reference["findings"]
            else:
                assert actual["exit"] == reference["exit"] and actual["stdout"] == reference["stdout"]
        records[label] = {"version": pin_state["version"], "profile_sha256": sha(contents),
                          "installed_member": member.is_file(), "checker_sha256": sha(Path(binary).read_bytes())}
    assert git("rev-parse","HEAD","HEAD^{tree}").decode().splitlines()==[ref,config["trees"][ref]]
    save("admission-accepted", {"mode": mode, "head": ref, "tree": config["trees"][ref],
                                "controller": os.environ["GITHUB_SHA"], "states": records})
    raise SystemExit(0)
if mode=="retired":
    package = Path(subprocess.check_output(["mise","-C",admission.parent,"where","http:trureturing-admission"],env=env,text=True).strip())
    name, = config["members"]
    member = package/"sources"/name
    assert sha(member.read_bytes())==config["members"][name] and member.stat().st_mode & 0o777==config["modes"][name]
    chosen=tomllib.loads(bound.decode())["vars"][config["key"]]
    wrong=config["partial_digest"]
    assert chosen==config["members"][name] and wrong!=chosen and bound.count(chosen.encode())==1
    pin(selected,bound.replace(chosen.encode(),wrong.encode()))
    rejected={}
    for entry,argv in entries.items():
        call=subprocess.run(argv,env=env,capture_output=True,timeout=2360)
        diagnostic=("sources/"+name+": SHA-256 differs from the published package member").encode()
        assert call.returncode and diagnostic in call.stdout+call.stderr,(entry,call.returncode,call.stdout[-1000:],call.stderr[-1000:])
        rejected[entry]=dict(exit=call.returncode,argv=argv)
        for stream in ("stdout","stderr"):
            data=getattr(call,stream)
            (out/("partial-binding-"+entry+"."+stream)).write_bytes(data)
            rejected[entry][stream]=sha(data)
    save("partial-binding",rejected)
for label,checker_data,admission_data in (("previous-checker",old,bound),("withdrawn-binding",selected,no_binding),("restored",selected,bound)):
    pin(checker_data,admission_data)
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
    system=system,arch=arch,binary_sha256=issued["binary_sha256"],members=config["members"],
    count=len(previous["direct"]["findings"]),aggregate_present=Path("Meta/tools-release.json").is_file()))
