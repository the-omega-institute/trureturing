"""Measure the actual plain-Make target plan and size the bound release before a full Linux build."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tomllib

tmp=Path(os.environ['RUNNER_TEMP'])
out=tmp/'fixed-prefetch-result'
out.mkdir()
refs=json.loads(os.environ['HISTORY_STRICT_REFS'])
head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert head==refs['candidate']
assert subprocess.check_output(['git','rev-parse','origin/dev'],text=True).strip()==refs['origin']
source=Path('Makefile').read_text()
final=next(line for line in source.splitlines() if 'trureturing-ci-check read-lean-plan "$$paths"' in line)
assert source.count(final)==1 and 'trureturing-scribe lean-inputs --affected' in source
copy='\t\tcp "$$work/plan.json" "$$RUNNER_TEMP/fixed-prefetch-result/plan.json"; cp "$$paths" "$$RUNNER_TEMP/fixed-prefetch-result/paths"'
planfile=tmp/'plan-snapshot.mk'
planfile.write_text(source.replace(final,copy))
assert not any(Path(p).exists() for p in ('tools','Meta/tools-release.json','.lake','build/tools-releases'))
subprocess.run(['make','-f',planfile,'test'],check=True)
plan=(out/'plan.json').read_bytes(); data=json.loads(plan)
tag='lean-modules-09fc31286a7ac791a9777f02bca7f1c99af95abd'
repo='the-omega-institute/trureturing'
import sys
def release_read(arguments):
    """Read the bound GitHub resource and respect a documented installation reset."""
    import time
    first=subprocess.run(arguments,capture_output=True)
    if not first.returncode:
        return first.stdout
    print(first.stderr.decode(errors='replace'),file=sys.stderr,flush=True)
    if b'API rate limit exceeded for installation' not in first.stderr or b'(HTTP 403)' not in first.stderr:
        first.check_returncode()
    quota=json.loads(subprocess.check_output(['gh','api','rate_limit']))['resources']['core']
    if quota['remaining']!=0:
        first.check_returncode()
    duration=max(1,quota['reset']-int(time.time())+2)
    if duration>3700:
        raise RuntimeError('Unexpected GitHub installation quota reset')
    print('Waiting for the installation quota reset',duration,'seconds',flush=True)
    time.sleep(duration)
    return subprocess.check_output(arguments)

def api(route):return json.loads(release_read(['gh','api','repos/'+repo+'/'+route]))
release=api('releases/tags/'+tag)
asset,=[a for a in release['assets'] if a['name']=='candidate-index.json']
raw=release_read(['gh','api','-H','Accept: application/octet-stream',f"repos/{repo}/releases/assets/{asset['id']}"])
digest=hashlib.sha256(raw).hexdigest()
assert asset['digest']=='sha256:'+digest=='sha256:1fd274bfa63c175763e010834296f0bb38481a6cb843bc75fde3c2fc16bbb657'
idx=json.loads(raw)
mathlib,=[v for v in json.loads(Path('lake-manifest.json').read_bytes())['packages'] if v['name']=='mathlib']
assert idx['source']==tag.removeprefix('lean-modules-') and idx['mathlib']==mathlib['rev']
named=set()
def collect(value):
    if isinstance(value,str) and value in idx['targets']:named.add(value)
    if isinstance(value,list):
        for item in value:collect(item)
    if isinstance(value,dict):
        for k,v in value.items():
            collect(k);collect(v)
collect(data)
closure=set(); stack=list(named)
while stack:
    n=stack.pop()
    if n in closure:continue
    closure.add(n)
    stack.extend(d for d in idx['targets'][n].get('deps',()) if d in idx['targets'] and d not in closure)
shards={idx['targets'][name]['shard'] for name in closure}
producer=api('compare/'+idx['source']+'...'+refs['origin'])
assert producer['behind_by']==0 and producer['merge_base_commit']['sha']==idx['source']
headers={key:len(val) if isinstance(val,(list,dict)) else str(val)[:80] for key,val in data.items()}
result=dict(candidate=head,origin=refs['origin'],producer=idx['source'],ahead=producer['ahead_by'],tag=tag,release_id=release['id'],
    index_digest=asset['digest'],index_id=asset['id'],mathlib=idx['mathlib'],profile={p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in ('Meta/ci-unit-definition/mise.toml','Meta/current-admission/mise.toml','.config/mise/conf.d/trureturing-compiler-cache.toml')},
    plan_digest=hashlib.sha256(plan).hexdigest(),fields=headers,indexed_named=len(named),closure=len(closure),
    shards=len(shards),compressed=sum(idx['shards'][sh]['bytes'] for sh in shards),available=shutil.disk_usage('.').free,
    platform=os.uname().sysname,arch=os.uname().machine)
(out/'selection.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
