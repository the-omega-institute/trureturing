"""Run the registered source checks with a released worker support package."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
host=Path.cwd()
base=os.environ['PINNED_HOST']
retired=os.environ['RETIRED_HOST']
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==retired
paths=subprocess.check_output(['git','diff','--no-renames','--name-only','-z',base,'HEAD'])
assert paths==b'Meta/tools-release.json\0'
(Path(os.environ['RUNNER_TEMP'])/'changed-paths').write_bytes(paths)
wf=(host/'.github/workflows/ci-current.yml').read_text()
section=re.search(r'^  source:\n(.*?)(?=^  [a-zA-Z0-9_-]+:\n)',wf,re.M|re.S).group(1)
workflow=section
start = "      - name: Verify the changed generation transport\n        shell: bash\n        run: |\n"
end = "      - name: Cache the tools used by the protected base snapshot\n"
assert workflow.count(start)==1 and workflow.count(end)==1
raw = workflow.split(start)[1].split(end)[0].splitlines()
assert all(line.startswith("          ") for line in raw)
shell = "\n".join(line[10:] for line in raw) + "\n"
groups = re.findall(r"^if .*?^fi\n",shell,re.M|re.S)
assert len(groups) == 4 and "".join(groups)==shell
rows={}
def execute(label,args,env,expected):
    p=subprocess.run(args,capture_output=True,env=env)
    (out/(label+'.stdout')).write_bytes(p.stdout)
    (out/(label+'.stderr')).write_bytes(p.stderr)
    rows[label]=dict(exit=p.returncode,tests=re.findall(r'Ran (\d+) tests?',p.stderr.decode(errors='replace')),stderr_sha256=hashlib.sha256(p.stderr).hexdigest())
    (out/'rows.json').write_text(json.dumps(rows,indent=2)+'\n')
    assert (p.returncode==0)==expected,(label,p.stderr[-800:])

for key,profile in [('original',None),('registered','Meta/lean-cache-ensure'),('other-release','Meta/scoped-report-workspace'),('restored','Meta/lean-cache-ensure')]:
    env=os.environ.copy()
    env.pop('PYTHONPATH',None)
    if profile:
        exe=subprocess.check_output(['mise','-q','-C',profile,'exec','http:trureturing-compiled-judge-runtime','--','sh','-c','command -v trureturing-compiled-judge-runtime'],text=True).strip()
        root=Path(exe).parent
        assert root.is_absolute() and root.is_dir() and not root.is_relative_to(host)
        env['PYTHONPATH']=str(root/'tools/scripts/worktree')
        pin=tomllib.loads(Path(profile,'mise.toml').read_text())['tools']['http:trureturing-compiled-judge-runtime']
        rows[key+'-binding']=dict(version=pin['version'],sources={name:hashlib.sha256(p.read_bytes()).hexdigest() for name in ['lean_artifact_inventory.py','lean_module_dag.py','lean_module_cache.py','lean_module_shards.py'] if (p:=Path(env['PYTHONPATH'])/name).is_file()})
    success=key in ('registered','restored')
    for idx in [2,3]:
        script=groups[idx]
        body=out/f'group-{idx+1}.sh'
        body.write_text(script)
        execute(key+'-group-'+str(idx+1),['bash','-e','-o','pipefail',body],env,success)
    # This is the real worker entry preceding assignment execution. A changed source must be rejected there.
    unit='e'*64
    case=out/key
    case.mkdir()
    (case/'plan').write_text(json.dumps({'compiler_dag':{'units':{unit:{'source':'.editorconfig','context':['compile','product','A']}}}}))
    (case/'assignment').write_text(json.dumps([unit]))
    (case/'receipts').write_text('{}')
    execute(key+'-worker',['python3','-B','src/D5Checks/unit_worker.py',case/'plan',case/'assignment',case/'receipts',case/'result'],env,False)
    err=(out/(key+'-worker.stderr')).read_text()
    assert ('Omega unit source differs from the plan' in err)==success and not (case/'result').exists()
    assert not (host/'tools').exists() and not list((host/'build/tools-releases').glob('*.tar.gz'))
for idx in [3,4]:
    assert rows['registered-group-'+str(idx)]['tests']==rows['restored-group-'+str(idx)]['tests'] and rows['registered-group-'+str(idx)]['tests']
