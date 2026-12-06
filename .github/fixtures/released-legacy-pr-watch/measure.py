"""Run the released legacy watcher through the fixed host on this Linux architecture."""
import hashlib
import json
import os
import platform
import subprocess
import tomllib
from pathlib import Path

arch = platform.machine()
assert arch in ('aarch64', 'x86_64') and platform.system() == 'Linux'
release = json.loads(os.environ['WATCH_RELEASE'])
head = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert head == os.environ['WATCH_HEAD']
for old in ('tools', 'Meta/tools-release.json', 'build/tools-releases'):
    assert not Path(old).exists(),old
source = arch == 'aarch64'
profile = Path('Meta/pr-watch/source' if source else 'Meta/pr-watch')
tool = 'cargo:chrono-harness/chrono-harness-pr' if source else 'http:chrono-pr'
selected = tomllib.loads((profile/'mise.toml').read_text())['tools'][tool]
subprocess.run(['mise','-C',profile,'install',tool],check=True)
binary = Path(subprocess.check_output(['mise','-C',profile,'which','chrono-pr','--tool',tool],text=True).strip())
digest = hashlib.sha256(binary.read_bytes()).hexdigest()
if source:
    assert selected['version']=='rev:'+release['source'] and selected['locked']=='true'
    packages = tomllib.loads((binary.parent.parent/'.crates.toml').read_text())['v1']
    package, = [k for k,bins in packages.items() if k.startswith('chrono-pr ') and 'chrono-pr' in bins]
    assert ('#'+release['source']+')') in package
else:
    assert 'sha256:'+digest == release['linux']
    package = selected['version']
    assert 'v'+package==release['tag']
green='b94854e819d249955a5b530a40d0e7d714a4234b'
closed='7d9d6d8eb3d59b0f2b9ca64eed5a1ec4863fc8dd'
actual = []
def exercise(pr,sha,budget,hold,result,rc):
    args=['make','pr-watch','PR_WATCH_EVENTS=legacy',f'PR={pr}',f'HEAD_SHA={sha}','PR_OPEN_BASE=dev',f'WATCH_TIMEOUT_SECONDS={budget}']
    with subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True) as p:
        if hold:
            p.wait(timeout=budget+70)
        out,err=p.communicate(timeout=budget+70)
        row=dict(pr=pr,sha=sha,held=hold,argv=args,exit=p.returncode,stdout=out.strip(),stderr=err.strip())
        actual.append(row)
        assert p.returncode==(2 if rc else 0) and f'outcome={result}' in out and out.strip().endswith('head_sha='+sha),row
        if rc:
            assert f'Error {rc}' in err,row

exercise(36970,green,90,False,'green',0)
exercise(40559,closed,90,False,'closed',4)
exercise(36970,'a'*40,60,False,'query-unavailable',69)
exercise(36970,'a'*40,15,True,'timeout',124)
out = Path(os.environ['RUNNER_TEMP'])/'delivery-linux.json'
out.write_text(json.dumps(dict(arch=arch,host=head,release=release,package=package,binary_sha256=digest,rows=actual),indent=2)+'\n')
print(out.read_text())
