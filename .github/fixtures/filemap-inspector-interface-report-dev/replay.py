"""Exercise the two existing Make entry points with the released host pins."""
from pathlib import Path
import hashlib, json, os, subprocess
# The legacy installer uses hashlib.file_digest from Python 3.11 or later.
import sys
if sys.platform == "darwin":
    DARWIN_PYTHON = Path("/opt/homebrew/bin")
    if (DARWIN_PYTHON/"python3").is_file():
        os.environ["PATH"] = str(DARWIN_PYTHON) + os.pathsep + os.environ["PATH"]
w=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';out.mkdir(exist_ok=True)
raw=json.loads(os.environ['INTERFACE_REFS']); tests={k:dict(base=v,head=raw['cold'][k]) for k,v in raw['full'].items()}
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def run(label,ref,args):
    git('switch','--quiet','--detach',ref)
    assert not git('status','--porcelain')
    p=subprocess.run(['make',*args],capture_output=True)
    for k in ['stdout','stderr']:(out/(label+'.'+k)).write_bytes(getattr(p,k))
    lines=(p.stdout+b'\n'+p.stderr).decode(errors='replace').splitlines()
    findings=[x for x in lines if x.startswith('FILEMAP-')]
    selected=[x for x in findings if ' lean-report-inputs.json:' in x]
    other=[x for x in findings if x not in selected]
    row=dict(exit=p.returncode,total=len(findings),selected=selected,other=hashlib.sha256('\n'.join(other).encode()).hexdigest(),infra=[x for x in lines if x.startswith('INFRASTRUCTURE_FAILURE')],revision=ref)
    print(label,row,flush=True);(out/(label+'.json')).write_text(json.dumps(row,indent=2)+'\n')
    return row
rows={}
for label,pair in tests.items():
    assert git('rev-parse',pair['head']+'^')==pair['base']
    assert git('diff','--name-status',pair['base'],pair['head'])=='D\tMeta/tools-release.json'
    assert not (w/'tools').exists() and not (w/'build/tools-releases').exists()
    clean=run(label+'-clean',pair['head'],['filemap-conform'])
    assert not (w/'tools').exists() and not (w/'build/tools-releases').exists()
    assert not clean['infra'] and clean['total']>0,clean
    rows[label]=dict(refs=pair,clean=clean)
    if label=='candidate':
        unit=run(label+'-unit',pair['head'],['ci-unit','UNIT=filemap'])
        assert clean['selected']==unit['selected']==[] and not unit['infra']
        assert unit['total']==clean['total'] and unit['other']==clean['other']
        rows[label]['unit']=unit
    elif label=='missing-host':
        assert any('Reg/lakefile.toml' in x for x in clean['selected']),clean
    else:
        assert clean['selected'],clean
before=rows['original']['clean']
for label in ['previous-runtime','previous-checker']:
    v=rows[label]['clean']
    assert v['selected']==before['selected'] and v['other']==before['other'],(v,before)
good=rows['candidate']['clean']
assert good['other']==before['other'] and before['total']-good['total']==len(before['selected'])
for label in ['original','candidate']:
    pair=tests[label];row=run(label+'-aggregate',pair['base'],['filemap-conform'])
    assert (w/'tools/scripts/report/lean-report-selection.py').is_file()
    assert not row['infra'] and not row['selected'],row
    rows[label]['aggregate']=row
assert rows['original']['aggregate']['other']==rows['candidate']['aggregate']['other']
part=out/'results.part';part.write_text(json.dumps(rows,indent=2)+'\n');part.replace(out/'results.json')
