"""Compare the installed FILEMAP and Tower readers on the selected host and on its bounded rule fixture."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

host=Path.cwd()
temp=Path(os.environ["RUNNER_TEMP"])
out=temp/"test-scope-replay"
out.mkdir(exist_ok=True)
cfg=json.loads(os.environ["TOWER_REFS"])
rows={}
def git(*args,cwd=host):
    return subprocess.check_output(["git",*args],cwd=cwd)
def save():
    (out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
def switch(sha):
    git("switch","--quiet","--detach",sha)
    assert git("rev-parse","HEAD").decode().strip()==sha and not git("status","--porcelain")
def measure(label, argv, cwd=host,env=None):
    p=subprocess.run(list(map(str,argv)),cwd=cwd,env=env,capture_output=True)
    (out/(label+".stdout")).write_bytes(p.stdout)
    (out/(label+".stderr")).write_bytes(p.stderr)
    return p
def resolve(profile,tool,exe=None,extra=None):
    command=["mise","-q","-C",profile,"exec","http:"+tool,"--","sh","-ec",'command -v "$1"',"sh",exe or tool]
    value=Path(subprocess.check_output(command,text=True,env=os.environ|(extra or {})).strip())
    assert value.is_absolute() and value.is_file()
    return value
def digest(data):
    return hashlib.sha256(data).hexdigest()
entries={}
for name,sha in cfg["cold"].items():
    switch(sha)
    assert git("rev-parse","HEAD^").decode().strip()==cfg["full"][name]
    assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
    for suffix,args in [("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])]:
        label=name+"-"+suffix
        p=measure(label,args)
        content=p.stdout+b"\n"+p.stderr
        findings=[s for s in content.splitlines() if s.startswith(b"FILEMAP-")]
        rows[label]=dict(exit=p.returncode,count=len(findings),sha=digest(b"\n".join(findings)),revision=sha,
                         reader_error=cfg['reader'].encode() in content and b"SHA-256 differs" in content)
        save()
        if name in ("original","candidate"):
            assert p.returncode==2 and findings and not rows[label]["reader_error"],(label,content[-900:])
        else:
            assert p.returncode and rows[label]["reader_error"],(label,content[-900:])
    if name in ("original","candidate"):
        assert rows[name+"-direct"]["sha"]==rows[name+"-registered"]["sha"]
        entries[name]=resolve("Meta/current-admission","trureturing-admission")
assert rows["original-direct"]["sha"]==rows["candidate-direct"]["sha"]
assert entries["original"]!=entries["candidate"]
switch(cfg["cold"]["candidate"])
scribe=resolve("Meta/local-gate","trureturing-scribe-lean-inputs","trureturing-scribe")
profile=host/".config/mise/conf.d"
reg_env=os.environ|{"MISE_OVERRIDE_CONFIG_FILENAMES":"reg-interface.toml","MISE_CEILING_PATHS":str(profile.parent)}
subprocess.run(["mise","-q","-C",profile,"exec","http:trureturing-interface-inventory","--","true"],env=reg_env,check=True)
reg=Path(subprocess.check_output(["mise","-q","-C",profile,"which","trureturing-reg-manifest","--tool","http:trureturing-interface-inventory"],env=reg_env,text=True).strip())
assert reg.is_file() and reg.is_absolute() and "shims" not in reg.parts
subprocess.run(["mise","-q","-C","Meta/inspector-manifests","exec","http:trureturing-compiled-judge-runtime","--","true"],check=True)
fixture=temp/"tower-source-snapshot"
fixture.mkdir()
selected=['.config/mise/conf.d/chrono-pr.toml', '.config/mise/conf.d/compiled-judge-runtime.toml', '.config/mise/conf.d/distribution.toml', '.config/mise/conf.d/lean-inspector.toml', '.config/mise/conf.d/lean-scoped-targets.toml', '.config/mise/conf.d/reg-interface.toml', '.config/mise/conf.d/reg-workspace.toml', '.editorconfig', '.github/scripts/install-tools.py', '.github/scripts/scribe-content-checks.sh', '.gitignore', 'Directory.Build.props', 'Directory.Packages.props', 'Makefile', 'Meta/FILEMAP.docs.reports.toml', 'Meta/FILEMAP.toml', 'Meta/ReportProducers/engine-build-inputs.json', 'Meta/ReportProducers/engine-compiled-sources.json', 'Meta/ReportProducers/engineering-project-inventory.json', 'Meta/ReportProducers/inspector-planning-sources.json', 'Meta/ReportProducers/inspector-report-inputs.json', 'Meta/ReportProducers/lean-build-lock.json', 'Meta/ReportProducers/lean-compiled-sources.json', 'Meta/ReportProducers/lean-managed-project.json', 'Meta/ReportProducers/lean-report-selector.json', 'Meta/ReportProducers/managed-analyzer-inputs.json', 'Meta/ReportProducers/report-shell-inputs.json', 'Meta/ReportProducers/scribe-content.json', 'Meta/ReportProducers/scribe-published-inputs.json', 'Meta/ReportProducers/source-rule-build-inputs.json', 'Meta/ReportProducers/truth-build-inputs.json', 'Meta/ReportProducers/truth-compiled-sources.json', 'Meta/ci-checks.json', 'Meta/ci-unit-definition/mise.toml', 'Meta/domains.yaml', 'Meta/engineering-projects.json', 'Meta/frozen-workspace/mise.toml', 'Meta/inspector-manifests/mise.toml', 'Meta/local-gate/mise.toml', 'Meta/scribe-content-checks/mise.toml', 'Reg/lake-manifest.json', 'Reg/lakefile.toml', 'global.json', 'lake-manifest.json', 'lean-report-inputs.json', 'src/D5Checks/host_lake.py', 'src/D5Checks/portable.py']
for filename in selected:
    path=fixture/filename
    path.parent.mkdir(exist_ok=True,parents=True)
    shutil.copy2(host/filename,path)
git("init","-q",cwd=fixture)
git("add","--",".",cwd=fixture)
git("-c","user.name=Tower fixture","-c","user.email=ci@example.invalid","commit","-qm","Use the retired host inputs for Tower",cwd=fixture)
base=git("rev-parse","HEAD",cwd=fixture).decode().strip()
env=os.environ|{"TRURETURING_SCRIBE_PROJECTION":str(scribe),"TRURETURING_REG_CONFIG_DIR":str(host/".config/mise/conf.d"),
                "TRURETURING_REG_MANIFEST":str(reg)}
registry=fixture/"Meta/ci-checks.json"
original=registry.read_bytes()
member=Path("managed/CheckMaterials/tools/TOWER.yaml")
valid=(entries["candidate"].parent/member).read_bytes()
assert (entries["original"].parent/member).read_bytes()==valid
# Change one YAML root key while preserving ordinary LF and indentation.
assert valid.count(b"schema_version:")==1
bad=valid.replace(b"schema_version:",b"fixture_version:")
def binding(value):
    registry.write_bytes(original.replace(digest(valid).encode(),digest(value).encode())+b"\n")
    git("add","Meta/ci-checks.json",cwd=fixture)
    bytes_=git("diff","--no-renames","--name-only","-z",base,"--",cwd=fixture)
    assert bytes_==b"Meta/ci-checks.json\0"
    (out/"registry-paths.nul").write_bytes(bytes_)
(out/"reports.nul").write_bytes(b"")
for version in entries:
    root=temp/("tower-"+version+"-malformed")
    shutil.copytree(entries[version].parent,root,symlinks=True)
    (root/member).write_bytes(bad)
bad_entries={version:temp/("tower-"+version+"-malformed")/"trureturing-admission" for version in entries}
def admission(label,exe,args):
    p=measure(label,[exe,*args],fixture,env)
    doc=json.loads(p.stdout) if p.stdout else {}
    diag=[[v["RuleId"]["Value"],v["Path"],v["Message"]] for v in doc.get("diagnostics",[])]
    rows[label]=dict(exit=p.returncode,executed=doc.get("executed",[]),diagnostics=diag)
    save()
    assert doc and b'INFRASTRUCTURE_FAILURE' not in p.stderr,(label,p.stderr[-1000:])
    return rows[label]
def current(label,exe):
    return admission(label,exe,["check-current","--changed-paths-from",out/"registry-paths.nul","--scoped-reports-from",out/"reports.nul","--scope-base",base])
binding(bad)
baseline=current("known-invalid-original",bad_entries["original"])
candidate=current("known-invalid-candidate",bad_entries["candidate"])
assert current("known-invalid-rollback",bad_entries["original"])==baseline
assert baseline["exit"]==0 and candidate["exit"]==1 and "SL-019" in baseline["executed"] and "SL-015" in candidate["executed"]
assert candidate["diagnostics"]==[["SL-019","tools/TOWER.yaml","invalid TOWER schema: tower root keys are not canonical"]]
one=admission("source-original",bad_entries["original"],["check-source","--current"])
two=admission("source-candidate",bad_entries["candidate"],["check-source","--current"])
assert one==two and "SL-019" not in one["executed"]
binding(valid)
assert current("valid-original",entries["original"])==current("valid-candidate",entries["candidate"])
wrong=current("digest-mismatch",bad_entries["candidate"])
assert wrong["exit"] and any(r[0]=="SL-015" for r in wrong["diagnostics"])
assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
for name in ("original","candidate"):
    switch(cfg["full"][name])
    for suffix,args in [("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])]:
        p=measure("historical-"+name+"-"+suffix,args)
        assert p.returncode==0,(name,p.stderr[-1000:])
        rows["historical-"+name+"-"+suffix]=dict(exit=p.returncode,sha=git("rev-parse","HEAD").decode().strip())
        save()
