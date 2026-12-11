"""Replay the documented post-B command on a recorded delivery and each singly rolled-back pin."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile

PROFILE = 'Meta/postb-readiness/mise.toml'
GUIDE = 'skills/autonomous-research/SKILL.md'
OP = 'tools/scripts/agent/openproblem'
SLUG = 'the-omega-institute/trureturing'
CI = 'http:trureturing-postb-ready'
SCRIBE = 'http:trureturing-scribe-codex-review-round'
LANE = 'op-fuluo'
PR = '19277'

def sha(data):return hashlib.sha256(data).hexdigest()
def load(p):return json.loads(p.read_bytes())
def write(p, value):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text(value);return p
def save(p,value):write(p,json.dumps(value,indent=2)+'\n')
def run(*args,cwd=None,env=None):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def git(root,*args):return run('git','-C',root,*args).decode().strip()
def repository(path,slug):
    path.mkdir();git(path,'init','-q');git(path,'remote','add','origin','https://github.com/'+slug+'.git')

def snapshots(root,pins):
    hist=root/'previous';repository(hist,SLUG+'-tools')
    git(hist,'fetch','-q','--filter=blob:none','--no-tags','--depth=1','origin',pins['aggregate']['source_sha'])
    git(hist,'checkout','FETCH_HEAD','--',OP)
    tree=root/'delivery';repository(tree,SLUG)
    sample=pins['sample'];head=sample['headRefOid'];base=sample['base']
    git(tree,'fetch','-q','--filter=blob:none','--no-tags','--depth=5','origin',head)
    git(tree,'update-ref','HEAD',head);git(tree,'update-ref','refs/remotes/origin/dev',base)
    assert sorted(git(tree,'diff','--name-only','origin/dev...HEAD').splitlines())==sorted(sample['files'])
    git(hist,'fetch','-q','--filter=blob:none','--no-tags','--depth=1','origin',pins['manual']['head'])
    selected=run('git','-C',hist,'show','FETCH_HEAD:'+pins['manual']['entry']).decode()
    old=(hist/pins['manual']['entry']).read_text()
    anchor='. "$BRIEF_ENTRY_DIR/common.sh"\n';assert old.count(anchor)==selected.count(anchor)==1
    assert old.split(anchor)[1]==selected.split(anchor)[1]
    return hist,tree,selected

def write_inputs(root,tree,sample,case):
    scratch=root/'scratch'
    if scratch.exists():shutil.rmtree(scratch)
    dossier=git(tree,'show','HEAD:Problems/fu-luo-decoherence-convexity.md')
    module='D5/S3/Quantum/Decoherence/FuLuoDecoherenceConvexityRefutation'
    save(scratch/'lanes'/f'{LANE}.json',dict(lane=LANE,branch=sample['headRefName'],worktree=str(tree),module=module,title=sample['title'],target_md=dossier,commit_subject=sample['subject'],gid=module+'.result'))
    write(scratch/'lanes'/f'{LANE}.target.md',dossier)
    write(scratch/'briefs/goal-artifact.yaml','GoalArtifact:\n  revisions:\n    - preserved delivered-head verification\n')
    flight=sample['flight']
    write(scratch/'logs'/f'implb-{LANE}-r1.log','FLIGHT '+flight+'\n')
    save(root/'flights'/flight/'attempt-1/result.json',{'conclusion':{'pr_number':int(PR),'verdict':'done','head':sample['headRefOid']}})
    if case=='missing-flight':(scratch/'logs'/f'implb-{LANE}-r1.log').unlink()

def controls(root,sample):
    bin=root/'bin'
    prefix='#!'+sys.executable+'\nfrom pathlib import Path\nimport json,os,sys\ns=json.loads(os.environ["SAMPLE"]);a=sys.argv[1:]\nwith Path(os.environ["RECEIPTS"]).open("a") as fp: print(json.dumps([Path(sys.argv[0]).name,a]),file=fp)\n'
    gh=write(bin/'gh',prefix+'''if a in (['pr','view','19277','--json','headRefOid','-q','.headRefOid'], ['pr','view','19277','-R','the-omega-institute/trureturing','--json','headRefOid','-q','.headRefOid']):
    print(s['headRefOid'])
elif a==['pr','view','19277','-R','the-omega-institute/trureturing','--json','title','--jq','.title']:
    print(s['title'])
else: raise SystemExit('unrecorded gh operation '+repr(a))
''');gh.chmod(0o755)
    make=write(bin/'make',prefix+'''assert a==['pr-watch','PR=19277','HEAD_SHA='+s['headRefOid']]
print('PR_WATCH_RESULT pr=19277 outcome='+('red' if os.environ['CASE']=='not-green' else 'green')+' head_sha='+s['headRefOid'])
''');make.chmod(0o755)
    # Preserve the public fetch/refspec while only transferring the data needed by the fixture.
    g=write(bin/'git','#!/bin/sh\nif [ "$1" = fetch ]; then shift; exec "'+shutil.which('git')+'" fetch --quiet --depth=1 --filter=blob:none --no-tags "$@"; fi\nexec "'+shutil.which('git')+'" "$@"\n');g.chmod(0o755)
    return bin

def qualifier(host,out,pins,mode,data):
    revision=git(host,'rev-parse','HEAD')
    assert revision==pins[mode] and not (host/'tools').exists()
    assert (host/'Meta/tools-release.json').exists()==(mode=='normal')
    current=(host/PROFILE).read_text();guide=(host/GUIDE).read_text();manual=pins['manual']
    assert guide.count('`'+manual['command']+'`')==1 and manual['url'] in guide
    historical,tree,updated=data
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        tmp=Path(name);fixture=tmp/'checkout';repository(fixture,SLUG)
        bin=controls(tmp,pins['sample'])
        install_env=os.environ|dict(MISE_DATA_DIR=str(tmp/'data'),MISE_CACHE_DIR=str(tmp/'cache'),MISE_STATE_DIR=str(tmp/'mise-state'),MISE_CEILING_PATHS=str(tmp),MISE_TRUSTED_CONFIG_PATHS=str(fixture),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
        env=install_env|dict(OP_SCRATCH=str(tmp/'scratch'),OP_STATE=str(tmp/'state'),SSHX_HOME=str(tmp/'flights'),PATH=str(bin)+os.pathsep+os.environ['PATH'],SAMPLE=json.dumps(pins['sample']))
        profile=fixture/PROFILE
        public=['/bin/bash',fixture/manual['entry'],LANE,PR]
        direct=shlex.split(manual['command']);direct[2]=str(fixture/direct[2]);direct[direct.index('$PWD')]=str(fixture);direct[-2:]=[LANE,PR]
        def replay(label,cmd,case='green'):
            target=out/label;target.mkdir(parents=True);calls=target/'calls.jsonl';calls.touch()
            write_inputs(tmp,tree,pins['sample'],case)
            proc=subprocess.run(cmd,cwd=fixture,env=env|dict(CASE=case,RECEIPTS=str(calls)),capture_output=True,timeout=200)
            (target/'stdout').write_bytes(proc.stdout);(target/'stderr').write_bytes(proc.stderr)
            scratch=tmp/'scratch';briefs={}
            for path in sorted((scratch/'briefs').glob('review-*.md')):
                shutil.copyfile(path,target/path.name);briefs[path.name]=sha(path.read_bytes())
            for path in (scratch/'logs').glob('*.log'):shutil.copyfile(path,target/path.name)
            result=dict(code=proc.returncode,stdout=proc.stdout.decode(),stderr=proc.stderr.decode(),calls=[json.loads(line) for line in calls.read_text().splitlines()],briefs=briefs)
            save(target/'result.json',result);return result
        def install(value):
            write(profile,value);run('mise','-C',profile.parent,'install',CI,SCRIBE,cwd=fixture,env=install_env)
        shutil.copytree(historical/OP,fixture/OP)
        baseline=replay('historical',public)
        assert baseline['code']==0 and baseline['stdout'].splitlines()[-1]=='READY' and len(baseline['briefs'])==6
        refused={case:replay('original-'+case,public,case) for case in ('not-green','missing-flight')}
        # Remove the old renderer, templates and helper scripts before exercising the guide command.
        shutil.rmtree(fixture/'tools')
        install(current)
        target_platform='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
        def binary(tool):
            path=Path(run('mise','-C',profile.parent,'which',tool,cwd=fixture,env=install_env).decode().strip())
            return sha(path.read_bytes())
        selected=binary('trureturing-postb-ready');scribe=binary('trureturing-scribe')
        assert selected==pins['release']['platforms'][target_platform]['binary'] and scribe==pins['scribe']['platforms'][target_platform]['binary']
        active=replay('guide',direct)
        entry=fixture/manual['entry']
        write(entry,updated.split('. "$BRIEF_ENTRY_DIR/common.sh"\n')[0]+'exit 88\n')
        shell=replay('public',public)
        for result in [active,shell]:
            assert result['code']==0 and result['stdout']==baseline['stdout'] and result['briefs']==baseline['briefs'], (result,baseline)
        for case,expected in refused.items():
            got=replay('selected-'+case,public,case)
            assert got==expected and got['code']==(13 if case=='not-green' else 11) and not got['briefs']
        rollbacks={}
        for key,value in [('ci',pins['rollback_ci']),('renderer',pins['rollback_renderer'])]:
            install(value)
            if key=='ci':assert binary('trureturing-scribe')==scribe
            else:assert binary('trureturing-postb-ready')==selected
            for label,cmd in [('guide',direct),('public',public)]:
                got=replay('rollback-'+key+'-'+label,cmd)
                assert got['code']!=0 and 'READY' not in got['stdout'].splitlines() and not got['briefs']
                if key=='ci':assert not got['calls']
                else:assert any(c[0]=='make' for c in got['calls'])
                rollbacks[key+'-'+label]=got['code']
        install(current)
        restored=replay('restored',public)
        assert restored==shell
        result=dict(revision=revision,mode=mode,system=platform.system(),arch=platform.machine(),selected=selected,scribe=scribe,rollback=rollbacks,inputs={PROFILE:sha(current.encode()),GUIDE:sha(guide.encode())},normal={k:baseline[k] for k in ('code','stdout','briefs')},sample=pins['sample'])
        save(out/'result.json',result);verify_one(result,out);return result

def verify_one(row,out):
    phases=['historical','guide','public','restored']
    for phase in phases:
        result=load(out/phase/'result.json');assert result['code']==0 and result['stdout']==row['normal']['stdout'] and result['briefs']==row['normal']['briefs'] and len(result['briefs'])==6
        assert result['stdout']==(out/phase/'stdout').read_text() and result['stdout'].splitlines()[-1]=='READY'
        assert all(sha((out/phase/name).read_bytes())==value for name,value in result['briefs'].items())
        assert all((out/phase/name).stat().st_size>5000 for name in result['briefs'] if '-r1.' in name)
    for case,code in [('missing-flight',11),('not-green',13)]:
        original=load(out/('original-'+case)/'result.json');chosen=load(out/('selected-'+case)/'result.json');assert chosen==original and chosen['code']==code
    for label,code in row['rollback'].items():
        result=load(out/('rollback-'+label)/'result.json')
        assert result['code']==code!=0 and not result['briefs'] and 'READY' not in result['stdout'].splitlines()

def verify_evidence(row,out):
    joint=load(out/'joint/result.json')
    for key in ['selected','scribe','sample','rollback']:assert row[key]==joint[key]
    verify_one(row,out);verify_one(joint,out/'joint')

def main():
    host,joint,binding,out=(Path(s).resolve() for s in sys.argv[1:]);pins=load(binding)
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        data=snapshots(Path(name),pins)
        normal=qualifier(host,out,pins,'normal',data);qualifier(joint,out/'joint',pins,'joint',data);verify_evidence(normal,out)
if __name__=='__main__':main()
