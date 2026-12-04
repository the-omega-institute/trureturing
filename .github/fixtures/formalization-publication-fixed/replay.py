"""Exercise both documented inventories on a real five-file formalization publication."""
import collections
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
host=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def save(file,value):
    (out/file).write_text(json.dumps(value,indent=2)+'\n')
candidate=os.environ['TEST_HOST_CANDIDATE']
base=os.environ['INVENTORY_BASE']
published=os.environ['INVENTORY_PUBLICATION']
skill='skills/codex-formalize/SKILL.md'
section=lambda ref:git('show',ref+':'+skill).split('git add -- <all-intended-source-and-generated-paths>\n',1)[1].splitlines()[0]
old=shlex.split(section(base));new=shlex.split(section(candidate))
assert old[-1]=='filemap-conform' and old[0]=='dotnet' and new==['make','filemap-conform']
assert git('rev-parse','HEAD')==candidate
assert git('diff','--name-only',base,candidate)==skill
paths=git('diff','--name-only','--diff-filter=A',published+'^1',published).splitlines()
assert len(paths)==5
mirror,=[f for f in paths if f.endswith('.md')]
was_present=all((host/f).is_file() for f in paths)
assert was_present or all(not (host/f).exists() for f in paths)
if was_present:
    for f in paths:assert git('rev-parse','HEAD:'+f)==git('rev-parse',published+':'+f),f
subprocess.run(['make','install-tools'],check=True)
env=os.environ|{'MISE_ACTIVATE_AGGRESSIVE':'1','DOTNET_NOLOGO':'1'}
rows={};diags={}
def call(label,command):
    with (out/(label+'.log')).open('wb') as f:
        status=subprocess.run(command,stdout=f,stderr=subprocess.STDOUT,env=env).returncode
    raw=(out/(label+'.log')).read_bytes()
    found=sorted(line.decode(errors='replace') for line in raw.splitlines() if line.startswith(b'FILEMAP-'))
    diags[label]=collections.Counter(found)
    rows[label]=dict(code=status,findings=len(found),sha256=hashlib.sha256('\n'.join(found).encode()).hexdigest(),
                     mirror=[line for line in found if mirror+':' in line])
    print(label,rows[label],flush=True)
    save(label+'.json',rows[label])
def check_document(label,command):
    git('restore','--source='+published,'--staged','--worktree','--',*paths)
    call(label+'-document',command)
    git('rm','--quiet','--force','--',mirror)
    call(label+'-omitted',command)
    extra=diags[label+'-omitted']-diags[label+'-document']
    missing=diags[label+'-document']-diags[label+'-omitted']
    assert not missing and sum(extra.values())==1 and next(iter(extra)).startswith('FILEMAP-GENERATED-STALE-INVENTORY '+mirror+':'),extra
    assert rows[label+'-omitted']['code']!=0
    git('restore','--source='+published,'--staged','--worktree','--',mirror)
check_document('original',old)
check_document('aggregate',new)
assert rows['aggregate-document']['code']==0
assert rows['aggregate-omitted']['code']==2
assert diags['original-omitted']-diags['original-document']==diags['aggregate-omitted']-diags['aggregate-document']
with tempfile.TemporaryDirectory(dir=out.parent) as temp:
    for name in ('tools','build/tools-releases','Meta/tools-release.json'):
        (host/name).rename(Path(temp)/Path(name).name)
    call('original-retired',old)
    assert rows['original-retired']['code']!=0
    check_document('retired',new)
    assert diags['retired-omitted']-diags['retired-document']==diags['aggregate-omitted']-diags['aggregate-document']
    assert not (host/'Meta/tools-release.json').exists() and not list((host/'build/tools-releases').glob('*.tar.gz'))
save('results.json',dict(candidate=candidate,base=base,publication=published,rows=rows,document_tracked_at_base=was_present))
