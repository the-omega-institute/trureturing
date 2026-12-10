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
spec = json.loads((fx/"workflow-tool-states.json").read_bytes())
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


"""Read the installed test scripts and use the actual workflow toolchain command."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import platform
import re
import shutil
import subprocess
import tarfile

def run_command(args,cwd,env):
    return subprocess.run(args,cwd=cwd,env=env,capture_output=True)
def check_inventory(script,directory,env):
    elan=Path(shutil.which('elan',path=env['PATH'])).resolve(strict=True)
    elan_home=directory/'elan inventory with spaces'
    (elan_home/'bin').mkdir(parents=True)
    (elan_home/'bin/elan').symlink_to(elan)
    for name in ['proof-a','proof-b']:
        toolchain=directory/name
        (toolchain/'bin').mkdir(parents=True)
        (toolchain/'bin/lean').touch(mode=0o700)
        p=run_command([elan,'toolchain','link',name,toolchain],directory,env|dict(ELAN_HOME=str(elan_home)))
        assert p.returncode==0,p.stderr
    expected=run_command([elan,'toolchain','list'],directory,env|dict(ELAN_HOME=str(elan_home)))
    assert expected.returncode==0 and all(n in expected.stdout for n in (b'proof-a',b'proof-b'))
    entries={name:os.readlink(elan_home/'toolchains'/name) for name in ['proof-a','proof-b']}
    p=run_command(['bash',script,elan_home],directory,env)
    assert p.returncode==0 and p.stdout==b'ELAN_CACHE_TOOLCHAINS\n'+expected.stdout
    assert entries=={name:os.readlink(elan_home/'toolchains'/name) for name in entries}
    bad=run_command(['bash',script],directory,env)
    assert bad.returncode==2 and b'ELAN_DIRECTORY is required' in bad.stderr
    return dict(listing=expected.stdout.decode().splitlines(),invalid=bad.returncode)
def check_scope(body,directory,env):
    repo=directory/'scope'
    repo.mkdir()
    script=repo/'tools/scripts/workflow/scribe-scope-paths.sh'
    script.parent.mkdir(parents=True)
    script.write_bytes(body)
    def git(*args):
        return subprocess.check_output(['git','-c','user.name=Scope','-c','user.email=scope@localhost',*args],cwd=repo)
    git('init','-q');git('add','tools');git('commit','-qm','Root')
    paths=directory/'changes'
    def one():return run_command(['bash',script,paths],directory,env)
    root=one()
    assert root.returncode==2 and b'SCRIBE_SCOPE_FIRST_PARENT_MISSING' in root.stderr
    target=repo/'Blueprint with space.md'
    target.write_text('scope\n');git('add',target.name);git('commit','-qm','Change Blueprint')
    found=one()
    assert found.returncode==0 and found.stdout==git('diff','--name-only','-z','HEAD^1','HEAD')==target.name.encode()+b'\0'
    for listing in [b'',b'Blueprint/D5/with spaces.scribe.cs\0deleted path.md\0Blueprint/D5/with spaces.scribe.cs\0']:
        paths.write_bytes(listing)
        got=one();assert got.returncode==0 and got.stdout==listing
    return dict(root=root.returncode,first_parent=found.stdout.hex(),explicit=2)
def install_toolchain(host,archived,directory,env):
    file=host/'lean-toolchain'
    cli=['mise','-C',str(host/'Meta/analysis-toolchain'),'exec','http:trureturing-lean-toolchain','http:elan-init','--','/usr/bin/env','-C',str(host),'trureturing-lean-toolchain']
    results={}
    for key,cmd in [('historical',['bash',archived]),('pinned',cli)]:
        dest=directory/(key+'.path')
        result=run_command([*cmd,file,'--github-path',dest],host,env)
        assert result.returncode==0,(key,result.stderr[-800:])
        lake=[l for l in result.stdout.decode().splitlines() if l.startswith('Lake version ')]
        assert len(lake)==1,(key,result.stdout[-500:])
        paths=dest.read_text().splitlines()
        assert len(paths)==1 and (Path(paths[0])/'lake').exists()
        empty=directory/'empty-toolchain';empty.write_text('')
        denied=run_command([*cmd,empty,'--github-path',dest],host,env)
        assert denied.returncode!=0
        results[key]=dict(lake=lake[0],paths=paths,invalid=denied.returncode)
    assert results['historical']==results['pinned'],results
    return results
def workflow_tools(host,fx,out,spec,env):
    controls=spec['workflow_scripts']
    platform_key={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    asset=controls['admission'][platform_key]
    raw=subprocess.check_output(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-harness-ci/releases/assets/'+str(asset['id'])])
    assert sha256(raw).hexdigest()==asset['sha256']
    with tarfile.open(fileobj=BytesIO(raw),mode='r:gz') as bundle,TemporaryDirectory(dir=out.parent) as tmp:
        directory=Path(tmp)
        evidence={}
        old={k:(fx/('old-'+k+'.sh')).read_bytes() for k in ('175','176','180')}
        for k,data in old.items():assert sha256(data).hexdigest()==controls['source'][k]
        for mode in ['release','old']:
            work=directory/mode;work.mkdir()
            versions={k:(bundle.extractfile(controls['fixtures'][k]).read() if mode=='release' else old[k]) for k in ('175','180')}
            assert all(versions[k]==old[k] for k in versions)
            script=work/'inventory.sh';script.write_bytes(versions['175'])
            evidence[mode]=dict(inventory=check_inventory(script,work,env),scope=check_scope(versions['180'],work,env))
        assert evidence['release']==evidence['old']
        evidence['toolchain']=install_toolchain(host,fx/'old-176.sh',directory,env)
        evidence['tree']=spec['selected_tree']
        (out/'workflow-script-observations.json').write_text(json.dumps(evidence,indent=2)+'\n')

assert git("rev-parse","HEAD")==spec["original"]
git("update-ref","refs/remotes/origin/dev",spec["base"])
apply("tools-parent.b64",spec["previous_tree"])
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
    if label=="selected":
        workflow_tools(host,fx,out,spec,env)
    assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    observed[label]=dict(tree=state["tree"],count=len(state["diagnostics"]),cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
