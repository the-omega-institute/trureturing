"""Exercise the two public FILEMAP commands through the original, reduced and retired hosts."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tarfile

host = Path.cwd()
control = Path(__file__).resolve().parent
config = json.loads((control/'selection.json').read_bytes())
out = Path(os.environ['RUNNER_TEMP'])/'partial-tools-evidence'
out.mkdir()
mode = os.environ['SUBJECT']
ref = config[mode]
profile = Path(config['profile'])
tools_pin = Path('Meta/tools-release.json')
member, = config['members']
expected = config['members'][member]
empty = f'FILEMAP-PATTERN-EMPTY {member}: non-run-local FILEMAP pattern matches no tracked repository path'
env = os.environ | dict(MISE_CEILING_PATHS=str(host.parent), MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_ACTIVATE_AGGRESSIVE='1',
                        SCRIBE_DOTNET=shutil.which('dotnet'), PYTHONDONTWRITEBYTECODE='1')
entries = {'direct':['make','filemap-conform'],'registered':['make','ci-unit','UNIT=filemap']}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git(*args, cwd=host):
    return subprocess.check_output(['git',*args],cwd=cwd)

def save(label, data):
    (out/(label+'.json')).write_text(json.dumps(data,indent=2)+'\n')

def run(label, name, argv):
    call = subprocess.run(argv,cwd=host,env=env,capture_output=True,timeout=1800)
    data = dict(exit=call.returncode, argv=argv)
    for stream in ('stdout','stderr'):
        raw = getattr(call,stream)
        (out/(label+'-'+name+'.'+stream)).write_bytes(raw)
        data[stream] = sha(raw)
    raw = (call.stdout+b'\n'+call.stderr).decode(errors='replace')
    data['findings'] = [line for line in raw.splitlines() if line.startswith('FILEMAP-')]
    return data,raw

def change(content, reduced=None):
    git('checkout','-q','--detach',ref)
    profile.write_bytes(content)
    paths = [str(profile)]
    if reduced is not None:
        tools_pin.write_text(json.dumps(reduced,indent=2)+'\n')
        paths.append(str(tools_pin))
    git('add','--',*paths)
    if git('diff','--cached','--name-only'):
        git('-c','user.name=Host qualification','-c','user.email=qualification@invalid','commit','-qm','Select the archive and checker under test')
    assert not git('status','--porcelain')

def install(label, reduced):
    target = config['aggregate'] if reduced is None else reduced
    record,raw = run(label,'install',['make','install-tools'])
    save(label+'-install',record)
    assert record['exit'] == 0,raw[-1800:]
    assert Path('tools/.release-sha256').read_text().strip() == target['sha256']
    assert Path(member).exists() == (reduced is None)
    if reduced is None:
        assert sha(Path(member).read_bytes()) == expected

def selftest(label):
    result,raw = run(label,'selftest',['make','selftest'])
    save(label+'-selftest',result)
    assert result['exit'] == 0 and 'SELFTEST PASS' in raw and 'GOVERNANCE tower=pass' in raw, raw[-1000:]
    return result['stdout']

def scan(label, *, reject=False):
    records = {}
    for name,argv in entries.items():
        result,raw = run(label,name,argv)
        records[name] = result
        save(label,records)
        if reject:
            assert result['exit'] and 'must be a registered check material with its selected SHA-256' in raw,raw[-1800:]
        elif result['findings']:
            assert result['exit'] == 2 and len(result['findings']) == len(set(result['findings'])),raw[-1800:]
        else:
            assert result['exit'] == 0,raw[-1800:]
    assert records['direct']['findings'] == records['registered']['findings']
    assert not git('status','--porcelain')
    return records['direct']['findings']

def inventory(archive):
    with tarfile.open(archive) as tar:
        records = {}
        for entry in tar:
            assert entry.isfile() and entry.name not in records
            records[entry.name] = (entry.mode,entry.size,hashlib.file_digest(tar.extractfile(entry),'sha256').hexdigest())
        return records

def package():
    source = host.parent/'tools-source'
    source_sha = config['aggregate']['source_sha']
    assert git('rev-parse','HEAD',cwd=source).decode().strip() == source_sha
    git('rm','-q','--',member,cwd=source)
    git('-c','user.name=Host qualification','-c','user.email=qualification@invalid','commit','-qm','Remove the Admission TOWER file from this local archive',cwd=source)
    reduced_sha = git('rev-parse','HEAD',cwd=source).decode().strip()
    assert git('diff','--name-status',source_sha,reduced_sha,cwd=source).decode().splitlines() == ['D\t'+member]
    directory=Path(os.environ['RUNNER_TEMP'])/'reduced-tools'
    subprocess.run([sys.executable,source/'package_release.py','--revision',reduced_sha,'--output-dir',directory],check=True)
    archive=directory/'trureturing-tools.tar.gz'
    reduced_digest=hashlib.sha256(archive.read_bytes()).hexdigest()
    cache=host/'build/tools-releases'
    original=cache/(config['aggregate']['sha256']+'.tar.gz')
    assert sha(original.read_bytes()) == config['aggregate']['sha256']
    old,new=inventory(original),inventory(archive)
    assert old.pop(member)[2] == expected and old == new
    shutil.copyfile(archive,cache/(reduced_digest+'.tar.gz'))
    save('archive-members',dict(original=config['aggregate'],reduced=reduced_digest,original_count=len(new)+1,reduced_count=len(new),removed={member:expected},source=reduced_sha))
    return dict(version='v0.0.0-pr.1.1.g'+reduced_sha[:12],sha256=reduced_digest,source_sha=reduced_sha,previous_pin=source_sha)

def one_extra(observed, baseline):
    assert empty not in baseline and observed.count(empty)==1 and [row for row in observed if row!=empty] == baseline

def main():
    assert git('rev-parse','HEAD','HEAD^{tree}').decode().splitlines()==[ref,config['trees'][ref]]
    git('update-ref','refs/remotes/origin/dev',config['base'])
    selected=profile.read_bytes()
    previous=git('show',config['base']+':'+str(profile))
    absent=b''.join(row for row in selected.splitlines(keepends=True) if not row.startswith((config['key']+' =').encode()))
    wrong=selected.replace(expected.encode(),b'0'*64)
    assert wrong!=selected and selected.count(expected.encode())==1
    assert [sha(raw) for raw in (previous,selected,absent)]==[config[k] for k in ('original','selected','no_binding')]
    if mode=='candidate':
        assert json.loads(tools_pin.read_bytes())==config['aggregate']
        install('original',None)
        assert scan('original')==[]
        baseline_selftest=selftest('original')
        reduced=package()
        change(selected,reduced)
        install('reduced',reduced)
        assert selftest('reduced') == baseline_selftest
    else:
        assert mode=='retired' and not Path('tools').exists() and not tools_pin.exists()
        reduced=None
    baseline = scan('selected')
    assert empty not in baseline
    if mode=='candidate':
        assert not baseline
    change(previous,reduced)
    old=scan('previous-checker')
    if mode=='candidate':
        one_extra(old,baseline)
    else:
        assert old==baseline
    change(absent,reduced)
    one_extra(scan('withdrawn-binding'),baseline)
    change(wrong,reduced)
    scan('partial-binding',reject=True)
    change(selected,reduced)
    assert scan('restored')==baseline
    if mode=='candidate':
        change(selected)
        install('full-restored',None)
        assert selftest('full-restored')==baseline_selftest
        assert scan('full-restored')==[]
    else:
        assert not tools_pin.exists() and not Path('tools').exists()
    assert git('rev-parse','HEAD').decode().strip()==ref
    binary = subprocess.check_output(['mise','-q','-C',profile.parent,'which','trureturing-ci-check','--tool','http:trureturing-ci-check'],env=env,text=True).strip()
    arch='linux-aarch64' if platform.system()=='Linux' else 'macos-aarch64'
    assert platform.machine() in ('aarch64','arm64')
    assert sha(Path(binary).read_bytes())==config['release']['files'][arch]['binary_sha256']
    save('accepted',dict(head=ref,tree=config['trees'][ref],controller=os.environ['GITHUB_SHA'],mode=mode,members=config['members'],count=len(baseline),platform=arch))
if __name__=='__main__':
    main()
