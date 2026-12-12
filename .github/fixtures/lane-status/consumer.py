"""Exercise the selected research status command and its original operator at the same host."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import io,json,os,shutil,subprocess,sys,tarfile

host, output, fixture=(Path(arg).resolve() for arg in sys.argv[1:])
bind=json.loads((fixture/'binding.json').read_bytes())
cmd,=[line for line in (host/'CLAUDE.md').read_text().splitlines() if '--lane-status "$PWD" "$lane"' in line and line.startswith('mise ')]
prof=host/'Meta/research-deposit/mise.toml';cfg=prof.read_bytes()
assert sha256(cfg).hexdigest()==bind['profile']
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host),'MISE_QUIET':'1','GH_PROMPT_DISABLED':'1','GIT_TERMINAL_PROMPT':'0'}
def call(*args,**kw):
    return subprocess.check_output([str(arg) for arg in args],**kw)
def api(path):
    return json.loads(call('gh','api',path))
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
installed=bind.get('installed')
selected_entry=host/'tools/scripts/agent/openproblem/lane.sh'
if installed:
    assert call('git','-C',host,'rev-parse','HEAD').decode().strip()==bind['head']
    assert pin==installed['selected']
    call(sys.executable,'-I','-B',host/'.github/scripts/install-tools.py','--archive-only',cwd=host,env=env)
    assert (host/'tools/.release-sha256').read_text().strip()==pin['sha256']
    assert sha256(selected_entry.read_bytes()).hexdigest()==installed['entry_digest']
    pin=installed['previous']
remote='the-omega-institute/trureturing'
tools='repos/'+remote+'-tools/releases/'
tag=api(tools+'tags/'+pin['version']);asset,=[v for v in tag['assets'] if v['name']=='trureturing-tools.tar.gz']
data=call('gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',tools+'assets/'+str(asset['id']))
assert sha256(data).hexdigest()==pin['sha256']==asset['digest'].removeprefix('sha256:')
rows={}
with TemporaryDirectory() as temp:
    t=Path(temp);oldhost=t/'original';oldhost.mkdir()
    old=oldhost/'tools/scripts/agent/openproblem/lane.sh';disp=oldhost/'tools/scripts/agent/seat/dispatch.sh'
    with tarfile.open(fileobj=io.BytesIO(data)) as packaged:
        for target in (old,disp):
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(packaged.extractfile(target.relative_to(oldhost).as_posix()).read())
    if installed:
        assert sha256(old.read_bytes()).hexdigest()==installed['previous_entry']
    origin=call('git','-C',host,'remote','get-url','origin').decode().strip()
    call('git','-C',oldhost,'init','-q')
    call('git','-C',oldhost,'remote','add','origin',origin)
    tree=t/'research tree';tree.mkdir()
    call('git','-C',tree,'init','-q');call('git','-C',tree,'-c','user.name=Research seat','-c','user.email=seat@example.invalid','commit','--allow-empty','-q','-m','Recorded reading')
    local=call('git','-C',tree,'rev-parse','HEAD').decode().strip()
    live=api('repos/'+remote+'/pulls/43094')
    if live['state']!='open':
        candidates=api('repos/'+remote+'/pulls?state=open&base=dev&per_page=50')
        live=next(v for v in candidates if v['head']['repo'] and v['head']['repo']['full_name']==remote)
    branch=live['head']['ref'];pr=live['number']
    head=call('git','-C',host,'ls-remote','origin',branch,env=env).decode().split()[0]
    assert head==live['head']['sha']
    base_env=env|dict(lane='research',LANE_SCRATCH=temp,LANE_FLIGHT_PREFIX='active',LANE_WORKTREE=str(tree),LANE_BRANCH=branch)
    def outcome(args,ctx):
        proc=subprocess.run(args,cwd=host,env=ctx,capture_output=True)
        return proc.returncode,proc.stdout,proc.stderr
    def old_read(ctx):return outcome(['bash',old,'status','research'],ctx)
    def selected(ctx):
        if installed:return outcome(['bash',selected_entry,'status','research'],ctx)
        return outcome(['bash','-c',cmd],ctx)
    def compare(key,ctx,markers,strict=True):
        before=old_read(ctx);after=selected(ctx)
        assert before[0]==after[0]==0 and before[2]==after[2]==b'',(before,after)
        for marker in markers:assert marker in before[1].decode() and marker in after[1].decode(),(key,marker,before,after)
        if strict:assert before==after,(key,before,after)
        else:
            static=lambda s: [l for l in s.splitlines() if not l.startswith(b'checks         ')]
            assert static(before[1])==static(after[1]) and b'checks         [' in after[1]
        rows[key]={'original':before[1].decode(),'selected':after[1].decode()}
        return after
    compare('live',base_env,[local,'clean          yes','remote         '+head,'pr             #'+str(pr)],False)
    (tree/'reading').write_text('changed')
    compare('dirty',base_env,['clean          no',head,'pr             #'+str(pr)],False)
    reclaimed=base_env|{'LANE_WORKTREE':str(t/'reclaimed')}
    compare('reclaimed',reclaimed,['head           (no worktree)','remote         '+head],False)
    empty=reclaimed|{'LANE_BRANCH':'lane/math/op-a030101'}
    expected=compare('empty',empty,['head           (no worktree)','remote         \n'])
    assert 'pr             ' not in expected[1].decode()
    binary=Path(call('mise','--quiet','-C',prof.parent,'exec','http:trureturing-research-deposit','--','which','trureturing-research-deposit',env=env).decode().strip())
    isolated=t/'commands';isolated.mkdir()
    for name in ['bash','git','dirname','cut','sed','mise']:
        (isolated/name).symlink_to(shutil.which(name))
    # Use local origin refs for diagnostics with an intentionally restricted executable path.
    call('git','-C',host,'remote','set-url','origin',tree)
    call('git','-C',oldhost,'remote','set-url','origin',tree)
    try:
        for key in ['failed','missing']:
            fake=isolated/'gh'
            if key=='failed':fake.write_text('#!/bin/sh\n[ -z "${STATUS_QUERY_CWD:-}" ] || pwd > "$STATUS_QUERY_CWD"\nexit 4\n');fake.chmod(0o755)
            else:fake.unlink()
            ctx=empty|{'PATH':str(isolated)}
            historical=old_read(ctx)
            current=selected(ctx) if installed else outcome([binary,'--lane-status',host,'research'],ctx)
            assert historical==current and current[0]==0 and (b'gh query unavailable' in current[1])==(key=='failed'),(key,historical,current)
            rows[key]={'original':historical[1].decode(),'selected':current[1].decode()}
            if installed and key=='failed':
                caller=t/'caller with spaces';caller.mkdir()
                capture=t/'query-cwd'
                for program in (old,selected_entry):
                    tested=subprocess.run(['bash',program,'status','research'],cwd=caller,env=ctx|{'STATUS_QUERY_CWD':str(capture)},capture_output=True)
                    assert (tested.returncode,tested.stdout,tested.stderr)==historical and Path(capture.read_text().strip()).samefile(caller)
                    capture.unlink()
    finally:
        call('git','-C',host,'remote','set-url','origin',origin)
        call('git','-C',oldhost,'remote','set-url','origin',origin)
    prof.write_bytes((fixture/'previous-profile.toml').read_bytes())
    try:
        rejected=selected(empty);assert rejected[0]!=0 and b'usage:' in rejected[2] and b'head           ' not in rejected[1],rejected
        assert old_read(empty)==expected
    finally:prof.write_bytes(cfg)
    restored=compare('restored',empty,['head           (no worktree)'])
    assert restored==expected
    if installed:
        prof.unlink()
        try:assert selected(empty)==expected
        finally:prof.write_bytes(cfg)
        verdict_env=base_env|{'LANE_RUNS_ROOT':str(t/'runs')}
        for seat,attempt,record in [('probe',1,{'mathematical_verdict':'propose'}),('b',1,{'status':'success'}),('rev-arch',2,{'verdict':'approve'}),('rev-qual',7,{'verdict':'reject'}),('rev-tests',2,{'verdict':'approve'})]:
            name=seat.replace('rev-','rev-a030101-') if seat.startswith('rev-') else seat+'-a030101'
            result=t/'runs'/('active-'+name)/('attempt-'+str(attempt))/'result.json'
            result.parent.mkdir(parents=True)
            result.write_text(json.dumps({'conclusion':record}))
        verdicts=outcome(['bash',selected_entry,'verdicts','a030101'],verdict_env)
        assert verdicts==(0,installed['verdicts'].encode(),b''),verdicts
result=dict(head=bind['head'],source=bind['release']['source'],rows=rows,live_pr=pr,remote_sha=head,withdrawn=rejected[0],restored=True)
if installed:result.update(archive=installed['selected']['sha256'],tools_source=installed['selected']['source_sha'],original=pin['sha256'],verdicts=True,no_profile=True)
output.write_text(json.dumps(result,indent=2)+'\n')
