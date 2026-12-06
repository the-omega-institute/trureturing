"""Replay the genuine FILEMAP commands against the selected and rolled-back packages."""
from pathlib import Path
import hashlib
import json
import os
import stat
import subprocess
import tomllib

out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
cfg = json.loads(os.environ["ADMISSION_READER_REFS"])
def fixture_git(*args):
    return subprocess.check_output(['git','-c','user.name=FILEMAP replay','-c','user.email=fixture@localhost',*args],text=True).strip()
def variant(base,edit):
    fixture_git('switch','--quiet','--detach',base)
    edit();fixture_git('add','-A')
    fixture_git('commit','-qm','Materialize one reader contract')
    return fixture_git('rev-parse','HEAD')
profile=Path(cfg['profile'])
new=profile.read_text()
assert cfg['head']==fixture_git('rev-parse','HEAD')
assert cfg['base']==fixture_git('rev-parse','HEAD^')
full={'original':cfg['base'],'candidate':cfg['head']}
prior=subprocess.check_output(['git','show',cfg['prior']+':'+cfg['profile']],text=True)
assert tomllib.loads(prior)['vars']==tomllib.loads(new)['vars']
full['previous-admission']=variant(cfg['head'],lambda:profile.write_text(prior))
for kind in ('without','wrong'):
    for name,info in cfg['readers'].items():
        line=info['key']+' = "'+info['digest']+'"\n'
        assert new.count(line)==1
        replacement='' if kind=='without' else line.replace(info['digest'],'f'*64)
        full[kind+'-'+name]=variant(cfg['head'],lambda:profile.write_text(new.replace(line,replacement)))
cfg['full']=full
cfg['cold']={name:variant(rev,lambda:Path('Meta/tools-release.json').unlink()) for name,rev in full.items()}

rows = {}
findings = {}


def git(*args):
    return subprocess.check_output(["git", *map(str, args)], text=True).strip()


def switch(sha):
    git("switch", "--quiet", "--detach", sha)
    assert git("rev-parse", "HEAD") == sha and not git("status", "--porcelain")


def measure(name, command=("filemap-conform",)):
    p = subprocess.run(["make", *command], capture_output=True)
    for ext, data in [("out", p.stdout), ("err", p.stderr)]:
        (out / f"{name}.{ext}").write_bytes(data)
    log = p.stdout + b"\n" + p.stderr
    lines = [s for s in log.splitlines() if s.startswith(b"FILEMAP-")]
    findings[name] = lines
    rows[name] = dict(revision=git("rev-parse", "HEAD"), exit=p.returncode, count=len(lines),
                      sha256=hashlib.sha256(b"\n".join(lines)).hexdigest())
    (out / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(name, rows[name], flush=True)
    return log


def retired():
    assert not Path("Meta/tools-release.json").exists()
    assert not Path("tools").exists()
    assert not list(Path("build/tools-releases").glob("*.tar.gz"))


for name, rev in cfg["cold"].items():
    switch(rev)
    assert git("rev-parse", "HEAD^") == cfg["full"][name]
    retired()
    log = measure(name)
    if name.startswith("wrong-") or name == "missing-source":
        reason = b"missing package member" if name == "missing-source" else b"SHA-256 differs"
        assert rows[name]["exit"] != 0 and reason in log, log[-1200:]
        selected = cfg["readers"].values() if name=="missing-source" else [cfg["readers"][name.removeprefix("wrong-")]]
        assert any(item["path"].encode() in log for item in selected), log[-1200:]
    else:
        assert rows[name]["exit"] == 2 and b"INFRASTRUCTURE_FAILURE" not in log
        measure(name+"-registered", ("ci-unit", "UNIT=filemap"))
        assert rows[name] == rows[name+"-registered"] and findings[name] == findings[name+"-registered"]
    retired()

original = findings["original"]
candidate = findings["candidate"]
assert findings["previous-admission"] == candidate
matched = {}
for name, (prefix,count) in {"yaml":(b" Library/queries.yaml:",2),"materials":(b" Meta/ci-checks.json:",3)}.items():
    affected = [line for line in original if prefix in line and (b"reader" in line or b"loader/schema verifier" in line or b"names YamlSubsetParser" in line or b"names RegisteredCheckMaterials" in line)]
    assert len(affected)==count, affected
    matched[name] = affected
def without(lines):
    return [line for line in original if line not in lines]
for name, other in (("yaml","materials"),("materials","yaml")):
    assert findings["without-"+name] == without(matched[other])
assert candidate == without(matched["yaml"]+matched["materials"])
switch(cfg["cold"]["candidate"])
mise_env = os.environ | {"MISE_OVERRIDE_CONFIG_FILENAMES":"mise.toml", "MISE_CEILING_PATHS":str(Path("Meta").resolve()), "MISE_ACTIVATE_AGGRESSIVE":"1"}
installed = Path(subprocess.check_output(["mise","-q","-C",Path(cfg["profile"]).parent,"where","http:trureturing-admission@"+cfg["version"]],env=mise_env,text=True).strip())
assert installed.is_absolute()
for name, info in cfg["readers"].items():
    member = installed/info["member"]
    assert member.is_file() and not member.is_symlink()
    data=member.read_bytes()
    assert stat.S_IMODE(member.stat().st_mode)==0o644 and hashlib.sha256(data).hexdigest()==info["digest"]
    for control in ("changed-content", "changed-mode", "missing-member"):
        try:
            if control == "changed-content":
                member.write_bytes(data+b"\n")
            elif control == "changed-mode":
                member.chmod(0o755)
            else:
                member.unlink()
            label=control+"-"+name
            log=measure(label)
            reason={"changed-content":b"SHA-256 differs","changed-mode":b"published mode","missing-member":b"missing package member"}[control]
            assert rows[label]["exit"] != 0 and reason in log and info["path"].encode() in log, log[-1500:]
        finally:
            member.write_bytes(data)
            member.chmod(0o644)
    measure("restored-"+name)
    assert findings["restored-"+name]==candidate
    logical=Path(info["path"])
    logical.parent.mkdir(parents=True,exist_ok=True)
    logical.write_bytes(data)
    git("add","-f","--",logical)
    git("-c","user.name=fixture","-c","user.email=fixture@localhost","commit","-qm","Track the compiled source before removing it")
    git("rm","-q","--",logical)
    assert git("diff","--cached","--name-status")=="D\t"+str(logical)
    measure("staged-"+name)
    assert all(line in findings["staged-"+name] for line in matched[name])
    git("reset","--hard",cfg["cold"]["candidate"])
    retired()

for name in ("original", "candidate"):
    switch(cfg["full"][name])
    pin = json.loads(Path("Meta/tools-release.json").read_bytes())
    measure(name + "-historical")
    assert Path("tools/.release-sha256").read_text().strip() == pin["sha256"]
    assert any(hashlib.file_digest(p.open("rb"), "sha256").hexdigest() == pin["sha256"]
               for p in Path("build/tools-releases").glob("*.tar.gz"))
    for path in (Path("tools"), Path("build/tools-releases")):
        path.rename(out.parent / (name + "-historical-" + path.name))
assert findings["original-historical"] == findings["candidate-historical"]
assert rows["original-historical"]["exit"] == rows["candidate-historical"]["exit"]
(out / "comparison.json").write_text(json.dumps({"resolved":{k:[v.decode() for v in values] for k,values in matched.items()}}, indent=2) + "\n")
