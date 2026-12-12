"""Exercise the issued caller against the ordinary installed Tools release on an ARM runner."""
from hashlib import sha256
from pathlib import Path
import base64
import json
import os
import platform
import runpy
import subprocess
import sys
import tarfile
import tempfile
area=Path(__file__).resolve().parent
binding=json.loads((area/'binding.json').read_bytes())
host=Path(sys.argv[1]).resolve()
result=Path(sys.argv[2]).resolve()
result.mkdir(parents=True,exist_ok=True)
repo='the-omega-institute/trureturing'
entry='tools/scripts/agent/land.sh'
def asset(package,dest):
    with dest.open('wb') as stream:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
            f"repos/{repo}-tools/releases/assets/{package['asset']}"],stdout=stream,check=True)
    assert sha256(dest.read_bytes()).hexdigest()==package['sha256']

selected=binding['selected']
assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()==selected['host']
assert json.loads((host/'Meta/tools-release.json').read_bytes())==selected['pin']
assert platform.machine() in ('arm64','aarch64')
with tempfile.TemporaryDirectory(dir=result.parent) as tmp:
    files=Path(tmp); baseline=files/'selected.tar.gz'; published=files/'fixed.tar.gz'; script=files/'land.sh'
    asset(selected['pin']|dict(asset=selected['asset']),baseline); asset(binding['fixed'],published)
    with tarfile.open(published) as fixed:
        content=fixed.extractfile(entry).read()
    assert sha256(content).hexdigest()==binding['operator']
    script.write_bytes(content)
    for name,digest in binding['profiles'].items():
        response=json.loads(subprocess.check_output(['gh','api',f"repos/{repo}/contents/{name}?ref="+binding['fixed_host']]))
        data=base64.b64decode(response['content'])
        assert sha256(data).hexdigest()==digest
        path=host/name
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(data)
    profile=host/'Meta/landing-pr'
    tool='http:chrono-pr'
    if platform.system()!='Darwin':
        profile=profile/'source'
        tool='cargo:chrono-harness/chrono-harness-pr'
    env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_YES='1')
    subprocess.run(['mise','--quiet','-C',profile,'install',tool],env=env,check=True)
    receipt=runpy.run_path(str(area/'exercise.py'))['execute'](host,baseline,result,released_operator=script)
    assert receipt['archive']==selected['pin']['sha256'] and receipt['operator']==binding['operator']
    assert {k:v['exit'] for k,v in receipt['observations'].items()}=={'merged':0,'closed':1,'stale':4}
    (result/'result.json').write_text(json.dumps(dict(selected=selected['host'],pin=selected['blob'],tree=binding['tree'],
        archive=binding['archive'],component=binding['component'],business=receipt,system=platform.platform()),indent=2)+'\n')
