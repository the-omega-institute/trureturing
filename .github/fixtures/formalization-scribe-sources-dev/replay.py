"""Read the actual formula and admission sources referenced by the guide on each checkout."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess
import tempfile
import tomllib

out=Path(os.environ['RUNNER_TEMP'])/'capacity-results'
out.mkdir()
revs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback')}
root=Path.cwd()
profile='Meta/scribe-emit'
tool='http:trureturing-scribe'
guide=Path('skills/codex-formalize/SKILL.md')
files={'Ast/FormulaDsl.cs':b'class FormulaDsl','Writers/LatexWriter.cs':b'class LatexWriter','Verification/DescribeContentGovernance.cs':b'ValidateReferencedNoteLocators'}
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def goto(k):
    git('switch','--quiet','--detach',revs[k])
    assert git('rev-parse','HEAD')==revs[k] and not git('status','--porcelain')
def read_sources(where):
    result={}
    for name,needle in files.items():
        p=where/name
        if not p.exists():
            result[name]=None
            continue
        raw=p.read_bytes()
        assert needle in raw
        result[name]=hashlib.sha256(raw).hexdigest()
    return result
results={}
def inspect(label, expected, *,broken=False):
    doc=guide.read_text()
    if 'scribe_package=$(mise ' in doc:
        block,=[s for s in re.findall(r'```sh\n(.*?)\n\s*```',doc,re.S) if 'scribe_package=$(mise ' in s]
        assert all('`'+name+'`' in doc for name in files)
        env=os.environ.copy()
        if broken:
            env.update(MISE_DATA_DIR=str(out/'bad-data'),MISE_CACHE_DIR=str(out/'bad-cache'))
        result=subprocess.run(['/bin/sh','-c',block],env=env,capture_output=True)
        (out/(label+'.err')).write_bytes(result.stderr)
        if broken:
            assert result.returncode!=0 and not result.stdout.strip(),(result.returncode,result.stdout)
            assert b'Checksum mismatch' in result.stderr and b'sha256:'+b'0'*64 in result.stderr, result.stderr
            results[label]={'exit':result.returncode}
            return
        assert result.returncode==0,(label,result.stderr[-1600:])
        loc=Path(result.stdout.decode().strip().splitlines()[-1])
        assert loc.is_absolute() and not loc.is_relative_to(root)
        data=read_sources(loc)
    else:
        assert all('`tools/StrataLint.Scribe/'+name+'`' in doc for name in files)
        data=read_sources(root/'tools/StrataLint.Scribe')
    assert all(bool(d)==expected for d in data.values()),(label,data)
    results[label]={'sources':data}
goto('rollback')
inspect('rollback-empty',False)
goto('retired')
inspect('retired-cold',True)
inspect('retired-warm',True)
pin=Path(profile)/'mise.toml'
old=pin.read_bytes()
try:
    cfg=tomllib.loads(old.decode())['tools'][tool]
    digest=cfg['checksum']
    assert digest.startswith('sha256:') and old.count(digest.encode())==1
    pin.write_bytes(old.replace(digest.encode(),b'sha256:'+b'0'*64))
    inspect('retired-bad-checksum',False,broken=True)
finally:pin.write_bytes(old)
assert not Path('tools').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
goto('base')
inspect('historical-empty',False)
subprocess.run(['make','install-tools'],check=True)
pininfo=json.loads(Path('Meta/tools-release.json').read_bytes())
archive=Path('build/tools-releases')/(pininfo['sha256']+'.tar.gz')
assert hashlib.sha256(archive.read_bytes()).hexdigest()==pininfo['sha256']
inspect('historical-installed',True)
goto('head')
inspect('ordinary',True)
assert results['retired-cold']==results['retired-warm']==results['historical-installed']==results['ordinary']
(out/'results.json').write_text(json.dumps(dict(**revs,platform=platform.system(),pin=cfg['version'],rows=results),indent=2)+'\n')
