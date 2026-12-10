"""Exercise the published rehead operation and its original rework-chain call."""
import hashlib
import shutil
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import sys
import tarfile
import tempfile

PROFILE="Meta/rehead/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-rehead"
ROOT="tools/scripts/agent/openproblem/"
def sha(data):return hashlib.sha256(data).hexdigest()
def raw(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def js(p):return json.loads(p.read_bytes())
def save(p,v):p.parent.mkdir(exist_ok=True,parents=True);p.write_text(json.dumps(v,indent=2)+'\n')
def legacy(tmp,binding):
    root=tmp/'legacy';root.mkdir()
    pin=binding['aggregate']
    archive=tmp/'trureturing-tools.tar.gz'
    raw('gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p',archive.name,'-O',archive)
    assert sha(archive.read_bytes())==pin['sha256']
    with tarfile.open(archive) as t:
        for m in t:
            if not m.isfile() or not m.name.startswith(ROOT):continue
            assert '..' not in Path(m.name).parts and not Path(m.name).is_absolute()
            dst=root/m.name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(t.extractfile(m).read());dst.chmod(m.mode&0o777)
    raw('git','init','--quiet',root)
    raw('git','-C',root,'remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    return root
def program(host,env,expected):
    scope=host/Path(PROFILE).parent
    raw('mise','-C',scope,'install',TOOL,cwd=host,env=env)
    exe=Path(raw('mise','-C',scope,'which','--tool',TOOL,'trureturing-scribe',cwd=host,env=env).decode().strip())
    natural=raw('mise','-C',scope,'exec',TOOL,'--','/bin/sh','-c','command -v trureturing-scribe',cwd=host,env=env).decode().strip()
    assert Path(natural).resolve()==exe.resolve()
    identity=dict(binary=sha(exe.read_bytes()),assembly_sha256=sha((exe.parent/'StrataLint.Scribe.dll').read_bytes()))
    assert all(expected[k]==v for k,v in identity.items()),(exe,identity,expected)
    return identity
DOSSIER="Problems/bassler-heinrich-kliesch-2024-global-zz-gate-time-bound.md"
def repository_case(host):
    content=(host/DOSSIER).read_bytes()
    assert content==raw("git","show","HEAD:"+DOSSIER,cwd=host)
    text=content.decode()
    title,=re.findall(r"^# (.+)$",text,re.M)
    gid,=re.findall(r"^  - (D5/[^\n]+\.result)$",text,re.M)
    problem=text.split("## Problem\n",1)[1].split("\n## Motivation",1)[0].strip()
    module=gid.rsplit(".",1)[0]
    assert (host/(module+".lean")).is_file() and (host/("Golden/Frozen/state/"+module+".lean.json")).is_file()
    values=dict(lane="global-zz-gates",title=title,module=module,gid=gid,target_md=problem,
        worktree=str(host),branch="fixture/global-zz-gates",commit_subject=title)
    return ("repository-dossier",values,b"GoalArtifact:\n  from: "+DOSSIER.encode()+b"\n",{},["scratch","spec.json"])

PR = 21369
HEAD = '81ee1c2b0e268e0d57f55e7b5e2f9816dea47007'
ZERO = '0' * 40
ANCHOR = 'The independent pre-freeze mirror checked that head and approved it.'
CASES = ('success', 'twice', 'identical', 'missing-rest', 'invalid-sha', 'absent', 'two-anchors',
         'failed-second-write', 'out-is-head', 'out-is-rest')
CHAIN = """import ast, runpy, sys
from pathlib import Path
source, lane, tree = sys.argv[1:]
scope = runpy.run_path(source)
chain = scope['Chain'](lane, tree)
seat = 'rework-' + lane + '-r2'
resume = seat + 'b'
nodes = list(ast.walk(ast.parse(Path(source).read_text())))
assignment, = [n for n in nodes if isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) == 'fixhead']
call, = [n for n in nodes if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call)
         and ast.unparse(n.value.func) == 'chain.python' and ast.literal_eval(n.value.args[0]) == 'briefgen/rehead.py']
scope.update(chain=chain, seat=seat, resume=resume)
exec(compile(ast.Module(body=[assignment, call], type_ignores=[]), source, 'exec'), scope)
"""

def prepare(host, project, hist):
    _, specimen, _, _, _ = repository_case(host)
    pr = json.loads(raw('gh','pr','view',PR,'-R','the-omega-institute/trureturing',
                        '--json','title,headRefName,headRefOid,url'))
    assert pr['headRefOid'] == HEAD
    tree = project/'reviewed'
    raw('git','init','--quiet',tree)
    raw('git','-C',tree,'fetch','--quiet','--depth=1','--no-tags','--filter=blob:none',
        'https://github.com/the-omega-institute/trureturing.git',HEAD)
    raw('git','-C',tree,'update-ref','HEAD',HEAD)
    assert raw('git','-C',tree,'rev-parse','HEAD').decode().strip() == HEAD
    spec = specimen | dict(title=pr['title'],worktree=str(tree),branch=pr['headRefName'])
    original = js(hist/ROOT/'briefgen/testdata/text.json')['rehead']['head']
    assert original.count('1'*40) == original.count(ANCHOR) == 1
    head = (pr['title']+'\n'+original.replace('1'*40,ZERO)).encode()
    rest = (host/DOSSIER).read_bytes()
    return spec,head,rest,pr

def execute(command,env,fixture,host,spec,head_bytes,rest_bytes,key,out,chain=False):
    if fixture.exists():
        shutil.rmtree(fixture)
    briefs = fixture/'briefs'
    lanes = fixture/'lanes'
    briefs.mkdir(parents=True)
    lanes.mkdir()
    lane = spec['lane']
    save(lanes/(lane+'.json'),spec)
    (lanes/(lane+'.target.md')).write_text(spec['target_md'])
    seat = 'rework-'+lane+'-r2'
    resume = seat+'b'
    head,rest,dest = (briefs/(s+'.md') for s in (resume+'.head',seat,resume))
    head.write_bytes(head_bytes)
    rest.write_bytes(rest_bytes)
    dest.write_text('preserve earlier result\n')
    paths = dict(head=head,rest=rest,resume=dest)
    previous,new = ZERO,HEAD
    if key == 'twice':
        head.write_bytes(ZERO.encode()+b'\r\n'+head_bytes)
    elif key == 'identical':
        new=ZERO
    elif key == 'missing-rest':
        rest.unlink()
        new='invalid'
    elif key == 'invalid-sha':
        new=HEAD.upper()
    elif key == 'absent':
        previous='f'*40
    elif key == 'two-anchors':
        head.write_bytes(head_bytes+ANCHOR.encode())
    elif key == 'failed-second-write':
        dest=briefs/'missing-directory'/'out.md'
    elif key == 'out-is-head':
        dest=head
    elif key == 'out-is-rest':
        dest=rest
    before={name:sha(path.read_bytes()) for name,path in paths.items() if path.is_file()}
    args=[lane,spec['worktree']] if chain else [head,rest,dest,previous,new,'rework round']
    child_env=env.copy()
    child_env.pop('OP_SCRATCH',None)
    if chain:
        child_env['OP_SCRATCH']=str(fixture)
    proc=subprocess.run(list(map(str,[*command,*args])),cwd=host,env=child_env,capture_output=True,timeout=120)
    out.mkdir(parents=True,exist_ok=True)
    (out/'stdout').write_bytes(proc.stdout)
    (out/'stderr').write_bytes(proc.stderr)
    files={}
    for name,path in paths.items():
        if path.is_file():
            value=path.read_bytes()
            (out/(name+'.md')).write_bytes(value)
            files[name]=sha(value)
    return dict(exit=proc.returncode, stdout=sha(proc.stdout), diagnostic=proc.stderr.split(None,1)[0].decode() if proc.stderr else '',
                before=before,files=files)

def qualifier(host,out,pins,mode,hist):
    out.mkdir(exist_ok=True,parents=True)
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    path=host/PROFILE
    current=path.read_bytes()
    m=pins['manual']
    guide=(host/GUIDE).read_text()
    assert m['url'] in guide and guide.count('`'+m['command']+'`')==1
    args=shlex.split(m['command'])
    assert args[-6:]==['HEAD','REST','OUT','OLD_SHA','NEW_SHA','NOTE']
    direct=[str(host) if arg=='$PWD' else arg for arg in args[:-6]]
    project=Path(os.environ['RUNNER_TEMP'])/('rehead-'+mode)
    project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),
                        MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch])
    spec,start,rest,pr=prepare(host,project,hist)
    (out/'source-brief.md').write_bytes(rest)
    save(out/'historical/input.json',dict(pr=pr,head=sha(start),rest=sha(rest),dossier=DOSSIER))
    script=hist/m['entry']
    old=[sys.executable,script]
    helper=project/'chain.py'
    helper.write_text(CHAIN)
    chain=[sys.executable,helper,hist/ROOT/'chains/runtime.py']
    def phase(label,cmd,child,keys=CASES,original_chain=False):
        return {key:execute(cmd,child,project/'fixture',host,spec,start,rest,key,out/label/key,original_chain) for key in keys}
    baseline=phase('historical',old,env)
    expected=baseline['success']
    before=phase('stages/original',chain,env,('success',),True)['success']
    assert before==expected and before['exit']==0
    assert baseline['failed-second-write']['exit']==11 and baseline['failed-second-write']['files']['head']==expected['files']['head']
    assert baseline['failed-second-write']['files']['resume']==baseline['failed-second-write']['before']['resume']
    assert baseline['missing-rest']['exit']==11 and baseline['two-anchors']['exit']==baseline['absent']['exit']==baseline['invalid-sha']['exit']==13
    original_tools=hist/'tools'
    withdrawn_tools=hist/'removed-tools'
    original_tools.rename(withdrawn_tools)
    try:
        normal=phase('selected',direct,env)
        assert normal==baseline,[(k,normal[k],baseline[k]) for k in CASES if normal[k]!=baseline[k]]
        path.write_text(pins['previous_profile'])
        rolled=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',direct,env,('success',))['success']
        assert rollback['exit']==2 and rollback['files']==rollback['before']
        path.write_bytes(current)
        assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,('success',))['success']
        assert restored==expected
    finally:
        path.write_bytes(current)
        withdrawn_tools.rename(original_tools)
    new=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+m['entry']+'?ref='+m['head'])
    original=script.read_bytes()
    _,body=original.split(b'\n',1)
    assert new.endswith(body)
    installed=hist/PROFILE
    installed.parent.mkdir(exist_ok=True,parents=True)
    installed.write_bytes(current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    try:
        script.write_bytes(new[:-len(body)]+b'raise RuntimeError("original rehead body withdrawn")\n')
        after=phase('stages/selected',chain,child,('success',),True)['success']
        assert after==before
        installed.write_text(pins['previous_profile'])
        rejected=phase('stages/rollback',old,child,('success',))['success']
        assert rejected['exit']==2 and rejected['files']==rejected['before']
        installed.write_bytes(current)
        assert phase('stages/restored',chain,child,('success',),True)['success']==after
    finally:
        script.write_bytes(original)
        installed.unlink()
    rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip()
    assert rev==pins[mode]
    info=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=rollback,restored=restored,normal=normal,
              public_rollback=rejected,boundary=after,owner=m['head'],source=sha(rest),
              inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',info)
    verify_one(info,out)
    shutil.rmtree(project)
    return info

def verify_one(info,folder):
    assert set(info['normal'])==set(CASES)
    meta=js(folder/'historical/input.json')
    assert meta['pr']['headRefOid']==HEAD and meta['pr']['url'].endswith('/pull/'+str(PR))
    assert sha((folder/'source-brief.md').read_bytes())==meta['rest']==info['source']
    def check(path,row):
        assert {p.stem:sha(p.read_bytes()) for p in path.glob('*.md')}==row['files']
        stdout=(path/'stdout').read_bytes() if (path/'stdout').exists() else b''
        stderr=(path/'stderr').read_bytes() if (path/'stderr').exists() else b''
        assert sha(stdout)==row['stdout'] and (stderr.split(None,1)[0].decode() if stderr else '')==row['diagnostic']
    for key,row in info['normal'].items():
        for phase in ('historical','selected'):
            check(folder/phase/key,row)
    data=info['normal']['success']
    assert data['before']['head']==meta['head'] and data['before']['rest']==meta['rest']
    assert info['boundary']==info['restored']==data
    for key in ('rollback','public_rollback'):
        assert info[key]['files']==info[key]['before']==data['before'] and info[key]['exit']==2
    for phase,row in [('rollback',info['rollback']),('restored',data),('stages/original',data),('stages/selected',data),
                      ('stages/rollback',info['public_rollback']),('stages/restored',data)]:
        check(folder/phase/'success',row)

def verify_evidence(info,path):
    joint=js(path/'joint/result.json')
    assert info['mode']=='normal' and joint['mode']=='joint' and info['inputs'][PROFILE]==joint['inputs'][PROFILE]
    for item,folder in [(info,path),(joint,path/'joint')]:
        assert item['rolled']!=item['selected']
        verify_one(item,folder)

def main():
    host,joint,binding,out=(Path(v).resolve() for v in sys.argv[1:])
    pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins)
        first=qualifier(host,out,pins,'normal',hist)
        qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(first,out)

if __name__=='__main__':
    main()
