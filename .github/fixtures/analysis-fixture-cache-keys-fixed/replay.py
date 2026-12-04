"""Evaluate the workflow's three restores using the original and released selection steps."""
import json, os, re, subprocess, sys
from pathlib import Path
import yaml

root=Path.cwd()
local=len(sys.argv)>1
out=Path(sys.argv[1])/'mac' if local else Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True,parents=True)
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
if local: revisions=json.loads((out.parent/'candidate.json').read_bytes())
else: revisions={k:os.environ['TEST_HOST_'+v] for k,v in [('base','BASE'),('head','CANDIDATE'),('rollback','ROLLBACK')]}
workflow='.github/workflows/lean-analysis-fixtures.yml'
pin='Meta/analysis-cache-keys/mise.toml'
assert git('diff','--name-only',revisions['head'],revisions['rollback'])==pin
original=git('rev-parse','HEAD')
env=os.environ|dict(MISE_ACTIVATE_AGGRESSIVE='1',MISE_CEILING_PATHS=str(root.parent),MISE_TRUSTED_CONFIG_PATHS=str(root),GITHUB_WORKSPACE=str(root),GITHUB_EVENT_NAME='workflow_dispatch',GITHUB_RUN_ID='47190720509',GITHUB_RUN_ATTEMPT='2',PYTHONDONTWRITEBYTECODE='1')
env.pop('GH_TOKEN',None)
if local:
    for key,folder in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:env[key]=str(out.parent.parent/'frozen-retirement'/folder)
def outputs(file):
    lines=iter(file.read_text().splitlines())
    values={}
    for line in lines:
        if '<<' in line:
            key,delim=line.split('<<',1)
            block=[]
            for row in lines:
                if row==delim:break
                block.append(row)
            else:raise ValueError('unclosed Actions output '+key)
            values[key]='\n'.join(block)
        else:
            key,value=line.split('=',1);values[key]=value
    return values
def act(label,cmd,fields,expected):
    path=out/(label+'.actions');path.write_text('existing=1\n')
    p=subprocess.run(['bash','-eo','pipefail','-c',cmd],env=env|dict(GITHUB_OUTPUT=str(path)),capture_output=True)
    (out/(label+'.stdout')).write_bytes(p.stdout);(out/(label+'.stderr')).write_bytes(p.stderr)
    assert p.returncode==expected,(label,p.returncode,expected,p.stderr[-1400:])
    vals=outputs(path)
    assert vals.pop('existing')=='1'
    if expected:
        assert not vals, (label,vals)
        return {}
    return {k:vals[k] for k in fields}
rows=[]
manifest=root/'Meta/ci-cache-paths.json'
oldexe=root/'tools/scripts/worktree/lean_actions.py'
assert not git('status','--porcelain')
try:
    for mode in ('base','head','rollback'):
        rev=revisions[mode]
        git('switch','--detach','--quiet',rev)
        doc=yaml.safe_load(git('show',rev+':'+workflow))
        job=doc['jobs']['analysis-fixtures']
        step,=[s for s in job['steps'] if s.get('id')=='keys']
        restore=[s['with'] for s in job['steps'] if s.get('uses')=='actions/cache/restore@v5']
        fields=sorted(set(re.findall(r'steps\.keys\.outputs\.(\w+)',json.dumps(restore))))
        assert len(fields)==7
        assert (root/pin).is_file()==(mode=='head')
        raw=manifest.read_bytes()
        original_toolchain=(root/'lean-toolchain').read_bytes()
        for case in ('valid','ordered','bad-project','bad-dependency','duplicate-path','bad-json','missing-toolchain','no-script'):
            temp=oldexe.with_suffix('.parked')
            try:
                data=json.loads(raw)
                if case=='ordered':
                    data['layers']['project']=['.lake/build/reg','.lake/build/bin']
                    data['layers']['dependency']=['.lake/packages/z','.lake/packages/a']
                if case=='bad-project':data['layers']['project']=['.lake/packages']
                if case=='bad-dependency':data['layers']['dependency']=['.lake/build']
                if case=='duplicate-path': data['layers']['project']=['.lake/build']*2
                manifest.write_bytes(raw if case in ('valid','no-script','missing-toolchain') else json.dumps(data).encode())
                if case=='bad-json':manifest.write_bytes(b'{')
                if case=='missing-toolchain':(root/'lean-toolchain').unlink()
                if case=='no-script':assert not temp.exists();oldexe.rename(temp)
                expected=0 if case in ('valid','ordered') or (case=='no-script' and mode=='head') else 2
                values=act(mode+'-'+case,step['run'],fields,expected)
                rows.append(dict(mode=mode,case=case,exit=expected,values=values))
            finally:
                manifest.write_bytes(raw)
                (root/'lean-toolchain').write_bytes(original_toolchain)
                if temp.exists():temp.rename(oldexe)
    for case in {v['case'] for v in rows}-{'no-script'}:
        old,new,back=[(v['exit'],v['values']) for v in rows if v['case']==case]
        assert old==new==back,(case,old,new,back)
    assert len(rows)==24
finally:
    git('switch','--detach','--quiet',original)
assert not git('status','--porcelain')
p=out/'results.part';p.write_text(json.dumps(rows,indent=2)+'\n');p.replace(out/'results.json')
