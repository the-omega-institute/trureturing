"""Check the released host registration with both Make entries on each installation tree."""
from pathlib import Path
import json,os,subprocess,shutil
# The legacy installer uses hashlib.file_digest from Python 3.11 or later.
import sys
if sys.platform == "darwin":
    DARWIN_PYTHON = Path("/opt/homebrew/bin")
    if (DARWIN_PYTHON/"python3").is_file():
        os.environ["PATH"] = str(DARWIN_PYTHON) + os.pathsep + os.environ["PATH"]
w=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';out.mkdir(exist_ok=True)
tests=json.loads(os.environ['AUTHORITY_REFS'])
catalog='Golden/gate-authority-roots.toml'
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def run(label,rev,command):
    git('switch','--quiet','--detach',rev)
    assert not git('status','--porcelain')
    res=subprocess.run(command,capture_output=True,cwd=w)
    (out/(label+'.stdout')).write_bytes(res.stdout);(out/(label+'.stderr')).write_bytes(res.stderr)
    lines=(res.stdout+b'\n'+res.stderr).decode(errors='replace').splitlines()
    findings=[x for x in lines if x.startswith('FILEMAP-')]
    row=dict(exit=res.returncode,total=len(findings),catalog=[x for x in findings if ' '+catalog+':' in x],
        infra=[x for x in lines if x.startswith('INFRASTRUCTURE_FAILURE')],revision=rev)
    (out/(label+'.json')).write_text(json.dumps(row,indent=2)+'\n')
    print(label,row['exit'],row['total'],row['catalog'],row['infra'][:1],flush=True)
    return row
rows={}
for label,pair in tests.items():
    assert git('rev-parse',pair['head']+'^')==pair['base']
    assert git('diff','--name-status',pair['base'],pair['head'])=='D\tMeta/tools-release.json'
    assert not (w/'tools').exists() and not (w/'build/tools-releases').exists()
    clean=run(label+'-clean',pair['head'],['make','filemap-conform'])
    assert not (w/'tools').exists() and not (w/'build/tools-releases').exists()
    if label=='candidate':
        unit=run(label+'-unit',pair['head'],['make','ci-unit','UNIT=filemap'])
        assert clean['catalog']==unit['catalog']==[] and clean['infra']==unit['infra']==[] and unit['total']==clean['total']
    elif label in ('original','previous-checker'):
        assert len(clean['catalog'])==3 and clean['exit']==2 and not clean['infra'],(label,clean)
    elif label=='previous-runtime':
        assert clean['exit']==2 and any('gate-authority --check failed' in x for x in clean['infra']),clean
    elif label=='previous-catalog':
        assert clean['exit']==2 and any('GATE_AUTHORITY_STALE' in x for x in clean['catalog']),clean
    rows[label]=dict(refs=pair,clean=clean)
for label in ['original','candidate']:
    pair=tests[label]
    result=run(label+'-aggregate',pair['base'],['make','filemap-conform'])
    assert (w/'tools/StrataLint.Cli/GateAuthority/GateAuthorityRootCatalogLoader.cs').is_file()
    assert not result['catalog'] and not result['infra'],result
    rows[label]['aggregate']=result
p=out/'results.part';p.write_text(json.dumps(rows,indent=2)+'\n');p.replace(out/'results.json')
