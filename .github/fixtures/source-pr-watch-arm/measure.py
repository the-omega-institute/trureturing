import hashlib
import json
import os
import platform
import subprocess
import tomllib
from pathlib import Path

targets = [
    (36970, 'b94854e819d249955a5b530a40d0e7d714a4234b', 'green', 0),
    (36970, 'a'*40, 'stale', 4),
    (40559, '7d9d6d8eb3d59b0f2b9ca64eed5a1ec4863fc8dd', 'closed', 4),
]
refs = json.loads(os.environ['WATCH_REFS'])
result = {'refs':refs,'platform':platform.platform(),'system':platform.system(),'arch':platform.machine(),'modes':{}}
outdir = Path(os.environ['RUNNER_TEMP'])/'pr-watch-evidence'
outdir.mkdir()
out = outdir/'receipts.json'
def git(*args):
    return subprocess.check_output(['git',*args], text=True).strip()
def pristine():
    for location in ('Meta/tools-release.json','tools/.release-sha256','tools/scripts/pr.sh','build/tools-releases'):
        assert not Path(location).exists(),location
for mode in ('retired','candidate','rollback','restored'):
    git('switch','--detach',refs[mode])
    pristine()
    variant = {'head':git('rev-parse','HEAD'),'tree':git('rev-parse','HEAD^{tree}'),'calls':[]}
    result['modes'][mode]=variant
    if mode!='retired':
        p=tomllib.loads(Path('Meta/pr-watch/mise.toml').read_text())['tools']['cargo:chrono-harness/chrono-harness-pr']
        subprocess.run(['mise','-C','Meta/pr-watch','install','cargo:chrono-harness/chrono-harness-pr'],check=True)
        exe=Path(subprocess.check_output(['mise','-C','Meta/pr-watch','which','chrono-pr','--tool','cargo:chrono-harness/chrono-harness-pr'],text=True).strip())
        with exe.open('rb') as f:
            digest=hashlib.file_digest(f,'sha256').hexdigest()
        selected=p['version'].removeprefix('rev:')
        metadata=tomllib.loads((exe.parent.parent/'.crates.toml').read_text())['v1']
        [package]=[pkg for pkg,binaries in metadata.items() if 'chrono-pr' in binaries and pkg.startswith('chrono-pr ')]
        assert p['version']=='rev:'+selected and ('#'+selected+')') in package,package
        variant.update(version=p['version'],source=selected,digest=digest,installed=package)
    for number,head,expected,code in targets[:1] if mode=='retired' else targets:
        args=['make','pr-watch','PR_WATCH_EVENTS=legacy',f'PR={number}','HEAD_SHA='+head,'PR_OPEN_BASE=dev','WATCH_TIMEOUT_SECONDS=60']
        trial=subprocess.run(args,capture_output=True,text=True,stdin=subprocess.DEVNULL,timeout=100)
        row={'argv':args,'exit':trial.returncode,'stdout':trial.stdout.strip(),'stderr':trial.stderr.strip()}
        variant['calls'].append(row)
        out.write_text(json.dumps(result,indent=2)+'\n')
        if mode=='retired':
            assert trial.returncode==2 and 'Meta/tools-release.json' in trial.stderr and 'PR_WATCH_RESULT' not in trial.stdout,row
        else:
            assert trial.returncode==(2 if code else 0) and 'outcome='+expected in trial.stdout,row
            assert trial.stdout.strip().endswith('head_sha='+head) and (not code or f'Error {code}' in trial.stderr),row
        pristine()
assert result['modes']['candidate']['tree']==result['modes']['restored']['tree']
assert git('diff','--name-only',refs['candidate'],refs['rollback'])=='Meta/pr-watch/mise.toml'
