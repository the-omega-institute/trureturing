"""Replay the documented Stage A command on a host checkout and its aggregate-free counterpart."""
import hashlib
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
import tomllib

PROFILE="Meta/stage-a-brief/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-stage-a"
SCRIPT="tools/scripts/agent/openproblem/add_base_blocks.py"
ROOT="tools/scripts/agent/openproblem/"
def sha(data):return hashlib.sha256(data).hexdigest()
def raw(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def js(p):return json.loads(p.read_bytes())
def save(p,v):p.parent.mkdir(exist_ok=True,parents=True);p.write_text(json.dumps(v,indent=2)+'\n')
def files_digest(source,files):return {name:sha((source/name).read_bytes()) for name in sorted(files) if (source/name).is_file()}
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
BASE=b'**Public surface is deliberate.** custom A\n\n**Imports are minimal and each is consumed.** B\n\n**Provenance is typed custom C\n\n'
NORMAL=b'Title\n## Steps\nExisting\n'
CASES=[
 ('default',['one.md'],{'one.md':NORMAL},{}),
 ('two-files',['first.md','second.md'],{'first.md':NORMAL,'second.md':b'\xef\xbb\xbf## Steps\r\nTwo\r\n'},{}),
 ('explicit',['--base','base.md','one.md','two.md'],{'base.md':BASE,'one.md':NORMAL,'two.md':NORMAL+b'**Public surface is deliberate.** copy\n'},{}),
 ('twice',['one.md','one.md'],{'one.md':NORMAL},{}),
 ('later-missing',['one.md','missing.md'],{'one.md':NORMAL},{}),
 ('no-steps',['one.md'],{'one.md':b'Title\n'},{}),('no-trailing-lf',['one.md'],{'one.md':b'## Steps'},{}),
 ('wrong-base',['--base','base.md','one.md'],{'base.md':b'bad\n','one.md':NORMAL},{}),
 ('absent-base',['--base','missing.md','one.md'],{'one.md':NORMAL},{}),
 ('no-outputs',['--base','base.md'],{'base.md':BASE},{}),('no-args',[],{},{}),
 ('invalid-flag',['--invalid-flag'],{},{}),('absent-scratch',['one.md'],{'one.md':NORMAL},{'OP_SCRATCH':None}),
 ('invalid-prefix',['one.md'],{'one.md':NORMAL},{'OP_NAME_PREFIX':'../bad'}),('selftest',['--selftest'],{},{}),
]
def cases(cwd,command,env,out,selected):
    rows={}
    for name,args,inputs,changes in selected:
        # Inputs are relative to the caller's checkout, including paths with spaces.
        folder=cwd/'stage-a fixture';folder.mkdir(exist_ok=True)
        for n,b in inputs.items():(folder/n).write_bytes(b)
        childenv=env.copy()
        for k,v in changes.items():
            if v is None:childenv.pop(k,None)
            else:childenv[k]=v
        actual=[str(Path(folder.name)/a) if a.endswith('.md') else a for a in args]
        run=subprocess.run([*command,*actual],cwd=cwd,env=childenv,capture_output=True,timeout=120)
        dest=out/name;dest.mkdir(parents=True,exist_ok=True)
        (dest/'stdout').write_bytes(run.stdout);(dest/'stderr').write_bytes(run.stderr)
        for n in inputs:(dest/n).write_bytes((folder/n).read_bytes())
        value=dict(exit=run.returncode,stdout=sha(run.stdout),files=files_digest(folder,inputs),
                   error=(run.stderr.split(None,1)[0].decode(errors='replace') if run.stderr else None))
        rows[name]=value
        for n in inputs:(folder/n).unlink()
        folder.rmdir()
    return rows
def program(host,env,expected):
    scope=host/Path(PROFILE).parent
    raw('mise','-C',scope,'install',TOOL,cwd=host,env=env)
    exe=Path(raw('mise','-C',scope,'which','--tool',TOOL,'trureturing-scribe',cwd=host,env=env).decode().strip())
    natural=raw('mise','-C',scope,'exec',TOOL,'--','/bin/sh','-c','command -v trureturing-scribe',cwd=host,env=env).decode().strip()
    assert Path(natural).resolve()==exe.resolve()
    identity=dict(binary=sha(exe.read_bytes()),assembly_sha256=sha((exe.parent/'StrataLint.Scribe.dll').read_bytes()))
    assert all(expected[k]==v for k,v in identity.items()),(exe,identity,expected)
    return identity
def qualifier(host,out,pins,mode,historical):
    host=Path(host).resolve();out.mkdir(parents=True,exist_ok=True)
    doc=(host/GUIDE).read_text()
    invocation,=re.findall(r'`(mise -C Meta/stage-a-brief [^`\n]+ add-base-blocks) \[--base SOURCE\] FILE…`',doc)
    cmd=[str(host) if a=='$PWD' else a for a in shlex.split(invocation)]
    p=host/PROFILE;current=p.read_bytes()
    assert (host/'Meta/tools-release.json').exists()==(mode=='normal')
    assert not (host/'tools').exists()
    slug={'Linux':'linux-aarch64','Darwin':'macos-aarch64'}[platform.system()]
    tmp=Path(os.environ.get('RUNNER_TEMP',str(out.parent)))/(mode+'-session');tmp.mkdir()
    env=os.environ|{'MISE_DATA_DIR':str(tmp/'data'),'MISE_CACHE_DIR':str(tmp/'cache'),'MISE_STATE_DIR':str(tmp/'state'),
        'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'OP_SCRATCH':str(tmp),
        'PYTHONDONTWRITEBYTECODE':'1','MISE_QUIET':'1'}
    selected=pins['release']['platforms'][slug]
    identity=program(host,env,selected)
    previous=cases(historical,[sys.executable,str(historical/SCRIPT)],env,out/'historical',CASES)
    now=cases(host,cmd,env,out/'selected',CASES)
    assert now==previous,{k:(previous[k],v) for k,v in now.items() if v!=previous[k]}
    p.write_text(pins['previous_profile'])
    try:
        # The previous Scribe ships the same executable name but predates this operation.
        before=program(host,env,pins['rollback_identity'][slug])
        failure=cases(host,cmd,env,out/'rollback',CASES[:1])['default']
        assert failure['exit']!=0 and failure['files']=={'one.md':sha(NORMAL)},failure
    finally:p.write_bytes(current)
    recovered=program(host,env,selected)
    restored=cases(host,cmd,env,out/'restored',CASES[:1])['default']
    assert recovered==identity and restored==now['default']
    assert not (host/'tools').exists()
    head=raw('git','rev-parse','HEAD',cwd=host).decode().strip()
    assert head==pins[mode]
    result=dict(revision=head,inputs={GUIDE:sha((host/GUIDE).read_bytes()),PROFILE:sha(current)},system=platform.system(),arch=platform.machine(),
                selected=identity,rolled=before,normal=now,rollback=failure,restored=restored,mode=mode)
    save(out/'result.json',result);return result
def verify_evidence(info,path):
    for mode in ['normal','joint']:
        folder=path if mode=='normal' else path/'joint'
        item=info if mode=='normal' else js(folder/'result.json')
        for name,args,inputs,changes in CASES:
            for source in ['historical','selected']:
                d=folder/source/name
                assert files_digest(d,inputs)==item['normal'][name]['files']
                assert sha((d/'stdout').read_bytes())==item['normal'][name]['stdout']
                assert (d/'stderr').is_file()
            assert (folder/'historical'/name/'stdout').read_bytes()==(folder/'selected'/name/'stdout').read_bytes()
            for n in inputs:assert (folder/'historical'/name/n).read_bytes()==(folder/'selected'/name/n).read_bytes()
        assert (folder/'rollback/default/one.md').read_bytes()==NORMAL and item['rollback']['exit']!=0
        assert (folder/'restored/default/one.md').read_bytes()==(folder/'selected/default/one.md').read_bytes()
        assert item['mode']==mode
    assert info['inputs'][PROFILE]==js((path/'joint/result.json'))['inputs'][PROFILE]
def main():
    host,joint,binding,out=map(lambda s:Path(s).resolve(),sys.argv[1:])
    out.mkdir(exist_ok=True)
    pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        hist=legacy(Path(temp),pins)
        normal=qualifier(host,out,pins,'normal',hist)
        qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(normal,out)
if __name__=='__main__':main()
