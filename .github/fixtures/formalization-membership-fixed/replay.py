"""Run the two documented frozen queries against the same working and staged records."""
from contextlib import contextmanager
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import shlex
import subprocess

root = Path.cwd()
out = Path(os.environ['RUNNER_TEMP']) / 'membership-results'
out.mkdir()
env = os.environ | {'DOTNET_NOLOGO':'1', 'DOTNET_CLI_TELEMETRY_OPTOUT':'1'}
base, head, retired, back = [os.environ['HOST_' + key] for key in ('BASE','HEAD','RETIRED','ROLLBACK')]
skill = 'skills/codex-formalize/SKILL.md'
pin = 'Meta/frozen-membership/mise.toml'
tool = 'http:trureturing-frozen-refresh'
placeholder = 'D5/path/Module.lean'
member = 'D5/S3/Arith/EuclidLemma.lean'
absent = 'D5/S3/Arith/UnregisteredMembershipFixture.lean'
def state(name):
    return Path('Golden/Frozen/state/' + name + '.json')
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def command(ref):
    doc = git('show',ref+':'+skill)
    source, = re.findall(r'check whether it is a frozen state member:\n\n```sh\n(.*?)\n```',doc,re.S)
    assert source.count(placeholder)==1
    return source
old = command(base)
new = command(head)
assert old.startswith('dotnet run ') and 'membership '+placeholder in new
assert git('diff','--name-only',retired,back)==pin
assert git('diff','--name-only',head,retired)=='Meta/tools-release.json'
cases = [('member',member,0),('absent',absent,1),('invalid','D5/noncanonical.lean',2),
         ('damaged',member,2),('deleted',member,1),('untracked',absent,0),
         ('staged-addition',absent,0),('staged-deletion',member,1)]
@contextmanager
def change(case):
    target, fresh = state(member), state(absent)
    original = target.read_bytes()
    assert not fresh.exists() and not git('ls-files','--',fresh)
    try:
        if case=='damaged':target.write_bytes(b'bad frozen state\n')
        if case=='deleted':target.unlink()
        if case=='staged-deletion':git('rm','--quiet','--',target)
        if case in ('untracked','staged-addition'):
            fresh.write_bytes(original)
            if case=='staged-addition':git('add','--',fresh)
        yield
    finally:
        if git('ls-files','--',fresh):git('restore','--staged','--',fresh)
        fresh.unlink(missing_ok=True)
        git('restore','--source=HEAD','--staged','--worktree','--',target)
        assert target.read_bytes()==original
rows = {}
def sample(label, source, name, expected, extra=None):
    proc = subprocess.run(['/bin/sh','-c',source.replace(placeholder,shlex.quote(name))],
                          env=env | (extra or {}),capture_output=True)
    prefix = out / label
    for suffix, raw in [('stdout',proc.stdout),('stderr',proc.stderr)]:
        prefix.with_suffix('.'+suffix).write_bytes(raw)
    row = dict(code=proc.returncode,stdout=proc.stdout.decode(errors='replace'),stderr=proc.stderr.decode(errors='replace'))
    rows[label]=row
    print(label, proc.returncode, flush=True)
    assert proc.returncode==expected, (label, row)
    return row
def matrix(group,source):
    for label,name,expected in cases:
        with change(label):
            row = sample(group+'-'+label,source,name,expected)
            if expected in (0,1):
                assert not row['stdout'] and not row['stderr'], (group,label,row)
            if label=='damaged':assert 'LEDGER_FROZEN_INVALID' in row['stderr']
def no_aggregate():
    for path in ('tools','Meta/tools-release.json','build/tools-releases'):
        assert not Path(path).exists(),path
def checkout(ref):
    git('switch','--quiet','--detach',ref)
    assert git('rev-parse','HEAD')==ref and not git('status','--porcelain')

checkout(retired)
no_aggregate()
matrix('retired',new)
row=sample('old-retired',old,member,1)
assert row['stdout'] or row['stderr']
sample('missing-mise',new,member,2,{'PATH':str(out/'no-commands')})
binary=Path(subprocess.check_output(['mise','-C',str(Path(pin).parent),'which','--tool',tool,'trureturing-frozen-refresh'],text=True).strip())
assert binary.is_file()
ledger=binary.with_name('managed')/'StrataLint.dll'
hidden=ledger.with_suffix('.held')
assert ledger.is_file() and not hidden.exists()
ledger.rename(hidden)
try:sample('missing-ledger',new,member,2)
finally:hidden.rename(ledger)
no_aggregate()
checkout(back)
no_aggregate()
for label,name in [('member',member),('absent',absent)]:
    row=sample('rollback-'+label,new,name,2)
    assert 'usage: trureturing-frozen-refresh' in row['stderr']
no_aggregate()
checkout(base)
subprocess.run(['make','install-tools'],check=True)
historical=json.loads(Path('Meta/tools-release.json').read_bytes())
archive=Path('build/tools-releases')/(historical['sha256']+'.tar.gz')
assert hashlib.sha256(archive.read_bytes()).hexdigest()==historical['sha256']
matrix('historical',old)
checkout(head)
matrix('candidate',new)
for label,_,_ in cases:
    assert rows['historical-'+label]==rows['candidate-'+label]==rows['retired-'+label],label
(out/'results.json').write_text(json.dumps(dict(base=base,head=head,retired=retired,rollback=back,
                    historical_pin=historical,installed_path=str(binary),platform=platform.system(),
                    machine=platform.machine(),rows=rows),indent=2)+'\n')
