"""Run both FILEMAP entries and the installed benchmark consumers in the retired candidate."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import base64
import json
import os
import platform
import subprocess
import sys

host = Path.cwd()
fx = Path(__file__).resolve().parent
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
spec = json.loads((fx/"brief-states.json").read_bytes())
owner = host.parent / "fork-protocol"
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent),
                        PYTHONDONTWRITEBYTECODE="1", SCOPE="218", REPEAT="0", SMOKE="false")

def git(*args,cwd=host):
    return subprocess.check_output(["git",*args],cwd=cwd,text=True).strip()

def apply(patch, tree):
    path = out.parent / "fork-state.patch"
    path.write_bytes(base64.b64decode((fx / patch).read_bytes(), validate=True))
    git("apply","--index","--",str(path))
    assert git("write-tree") == tree
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select benchmark registration state")


"""Read the three brief texts through the guide and reproduce the source-volume sieve."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess

def exercise_texts(host,out,spec,env,replay_sieve):
    spec=spec['texts']
    doc=host/'docs/CONTRIBUTING.md'
    para,=[l for l in doc.read_text().splitlines() if l.startswith('When preparing a research assignment,')]
    paths=re.findall(r'\]\(([^)]+)\)',para)
    assert set(paths)==set(spec['notes'])
    actual={p:sha256((doc.parent/p).read_bytes()).hexdigest() for p in paths}
    assert actual==spec['notes']
    assert not (host/'Meta/tools-release.json').exists() and not (host/'tools').exists()
    if not replay_sieve:return
    theory=host.parent/'source-volume'
    head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=theory,text=True).strip()
    assert head==spec['volume']
    command=['make','--no-print-directory','erdos699-prime-gap']
    pin=theory/'Meta/erdos699-prime-gap/mise.toml'
    assert sha256(pin.read_bytes()).hexdigest()==spec['profile']
    localenv=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(theory),MISE_AUTO_INSTALL='1',MISE_CEILING_PATHS=str(theory.parent))
    rows={}
    for label,extra,code in [('issued',[],0),('invalid',['PRIME_GAP_ENDPOINT=2'],2),('withdrawn',[],2),('restored',[],0)]:
        backup=pin.with_suffix('.withheld')
        if label=='withdrawn':pin.rename(backup)
        try:
            p=subprocess.run(command+extra,cwd=theory,env=localenv,capture_output=True)
        finally:
            if label=='withdrawn':backup.rename(pin)
        (out/('sieve-'+label+'.stdout')).write_bytes(p.stdout)
        (out/('sieve-'+label+'.stderr')).write_bytes(p.stderr)
        assert p.returncode==code,(label,p.stderr[-600:])
        if code==0:
            assert sha256(p.stdout).hexdigest()==spec['expected']
            assert json.loads(p.stdout)['max_consecutive_gap']==292
        elif label=='invalid':
            assert b'invalid bound/segment size' in p.stderr
        else:
            assert b'Meta/erdos699-prime-gap/mise.toml' in p.stderr and b'No rule to make target' in p.stderr,p.stderr[-750:]
        rows[label]=dict(code=code,sha256=sha256(p.stdout).hexdigest())
    (out/'brief-and-sieve.json').write_text(json.dumps(dict(notes=actual,volume=head,pin=spec['profile'],sieve=rows),indent=2)+'\n')

"""Run historical and selected publication contracts through Make using disposable local Git remotes."""
from hashlib import sha256
from pathlib import Path
import base64
import json
import platform
import runpy
import subprocess

def publication(host,fx,out,spec,apply):
    proof=spec["publication"]
    trial=runpy.run_path(str(fx/"worktree-publication-trial.py"),run_name="retired_publication")
    assert sha256((fx/"worktree-publication-trial.py").read_bytes()).hexdigest()==proof["driver"]
    selected=subprocess.check_output(["git","rev-parse","HEAD"],text=True,cwd=host).strip()
    platform_name={"Linux":"ubuntu-24.04-arm","Darwin":"macos-26"}[platform.system()]
    archived=proof["expected"][platform_name]
    def validate(mode,record):
        expected=archived[mode]
        assert record["install"]["version"]==expected["install"]["version"]
        if platform.system()=="Darwin":
            assert record["install"]["sha256"]==expected["install"]["sha256"]
        else:
            assert record["install"]["package"]==expected["install"]["package"]
        assert set(record["cases"])==set(expected["cases"])
        for name,obs in record["cases"].items():
            for field in ("exit","keys","relation","status","advanced"):
                assert obs[field]==expected["cases"][name][field],(mode,name,field)
    records={}
    for mode in ("head","rollback","restored"):
        if mode=="rollback":apply("publication-pin-rollback.b64",proof["rollback_tree"])
        if mode=="restored":subprocess.run(["git","checkout","--quiet","--detach",selected],cwd=host,check=True)
        sha=subprocess.check_output(["git","rev-parse","HEAD"],cwd=host,text=True).strip()
        record=trial["measure"](mode,{mode:sha},None)
        validate(mode,record)
        records[mode]=record
        (out/"publication.json").write_text(json.dumps(records,indent=2)+"\n")

assert git("rev-parse","HEAD")==spec["original"]
git("update-ref","refs/remotes/origin/dev",spec["base"])
apply("briefs-parent.b64",spec["previous_tree"])
base=git("rev-parse","HEAD")
observed={}
for label,state in spec["states"].items():
    git("checkout","-q","--detach",base)
    if state["patch"]:
        apply(state["patch"],state["tree"])
    assert git("rev-parse","HEAD^{tree}")==state["tree"]
    for mode,cmd in (("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])):
        run=subprocess.run(cmd,env=env,capture_output=True)
        (out/(label+"-"+mode+".stdout")).write_bytes(run.stdout)
        (out/(label+"-"+mode+".stderr")).write_bytes(run.stderr)
        diagnostics=sorted(v.decode() for v in (run.stdout+b"\n"+run.stderr).splitlines() if v.startswith(b"FILEMAP-"))
        assert run.returncode==2 and diagnostics==state["diagnostics"]
    if label!="previous":
        exercise_texts(host,out,spec,env,label=="selected")
        publication(host,fx,out,spec,apply)
    assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    observed[label]=dict(tree=state["tree"],count=len(state["diagnostics"]),cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
