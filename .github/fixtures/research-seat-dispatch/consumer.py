"""Compare the two installed operator packages, withdraw just the seat profile, and restore it."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,io,json,os,re,subprocess,sys,tarfile
from replay_tools import test_tools
host,out,fixture=map(lambda x:Path(x).resolve(),sys.argv[1:])
binding=json.loads((fixture/'binding.json').read_bytes())
profile=host/'Meta/research-seat-attempt/mise.toml'
selected=profile.read_bytes()
def sha(data):return hashlib.sha256(data).hexdigest()
def call(*args,**kw):return subprocess.check_output(list(map(str,args)),**kw)
def api(r):return json.loads(call('gh','api',r))
assert sha(selected)==binding['profile']
assert call('git','-C',host,'rev-parse','HEAD').decode().strip()==binding['head']
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
assert pin==binding['pin']
upstream=fixture/'upstream'
runner=upstream/'skills/sshx/scripts/run-codex-worker.sh'
assert sha(runner.read_bytes())==binding['runner_sha256']
tool='http:trureturing-seat-attempt'
native_env=os.environ|dict(MISE_CEILING_PATHS=str(host.parent),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_QUIET='1')
call('mise','--quiet','-C',profile.parent,'install',tool,env=native_env)
binary=Path(call('mise','--quiet','-C',profile.parent,'which','trureturing-seat-attempt','--tool',tool,env=native_env).decode().strip())
assert sha(binary.read_bytes()) in [j['binary'] for j in binding['release']['platforms'].values()]
def archive(pin):
    tag=api('repos/the-omega-institute/trureturing-tools/releases/tags/'+pin['version'])
    asset,=[x for x in tag['assets'] if x['name']=='trureturing-tools.tar.gz']
    blob=call('gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(asset['id']))
    assert sha(blob)==pin['sha256']==asset['digest'][7:]
    return blob
def install(content, pin, archive_dir):
    path=archive_dir/(pin['sha256']+'.tar.gz')
    if not path.exists():
        path.write_bytes(content)
    lock=host/'Meta/tools-release.json'
    lock.write_text(json.dumps(pin,indent=2)+'\n')
    call(sys.executable,'-I','-B',host/'.github/scripts/install-tools.py','--archive-only','--archive',path,cwd=host,env=native_env)
    assert (host/'tools/.release-sha256').read_text().strip()==pin['sha256']
    name='tools/scripts/agent/openproblem/lane.sh'
    with tarfile.open(path) as tar:
        assert (host/name).read_bytes()==tar.extractfile(name).read()
before=archive(binding['previous']); after=archive(binding['pin'])
guide=(host/'CLAUDE.md').read_text()
public,=[l for l in guide.splitlines() if l.startswith('mise ') and 'run dispatch-lane-seat --' in l]
lane=host/'tools/scripts/agent/openproblem/lane.sh'
brief=fixture/'brief.md'
observed={}
with TemporaryDirectory() as tmp:
    w=Path(tmp).resolve()
    trees={}
    for name in ('lane','review-arch','review-qual','review-tests'):
        dest=w/name;call('git','init','-q',dest)
        call('git','-C',dest,'-c','user.name=Lane reader','-c','user.email=lane@example.invalid','commit','--allow-empty','-q','-m','Research input')
        call('git','-C',dest,'update-ref','refs/remotes/origin/dev','HEAD')
        trees[name]=dest
    bins=w/'bin';test_tools(bins,upstream)
    plugins=w/'plugins';plugins.mkdir();(plugins/'1.0.0-beta.58').symlink_to(upstream,target_is_directory=True)
    for state in ('original','selected','withdrawn','restored'):
        if state=='original':
            install(before,binding['previous'],w)
        elif state=='selected':
            install(after,binding['pin'],w)
        else:
            assert (host/'tools/.release-sha256').read_text().strip()==binding['pin']['sha256']
        profile.write_bytes((fixture/'previous.toml').read_bytes() if state in ('original','withdrawn') else selected)
        runs=w/state;runs.mkdir()
        scratch=runs/'scratch';scratch.mkdir()
        old=runs/'migration-probe-a030101/attempt-9';old.mkdir(parents=True)
        (old/'result.json').write_text('{"conclusion":{"mathematical_verdict":"propose"}}')
        env=native_env|dict(PATH=str(bins)+':'+os.environ['PATH'],SSHX_HOME=str(runs),LANE_RUNS_ROOT=str(runs),LANE_SCRATCH=str(scratch),
            OP_SCRATCH=str(scratch),OP_STATE=str(scratch/'state'),TMPDIR=str(w),SSHX_PLUGIN_ROOT=str(plugins),LANE_FLIGHT_PREFIX='migration',
            LANE_WORKTREE=str(trees['lane']),LANE_REV_WORKTREE_PREFIX=str(w/'review'),DISPATCH_GATE_ROUNDS='1',DISPATCH_GATE_SLEEP='0',FAKE_MODE='success')
        active=state in ('selected','restored');rows=[]
        sequence=[('probe',[brief],'propose',1),('build',[brief],'success',1),('review',['8247',brief],'approve',3),('probe',[brief],'revise',1)]
        for verb, args, verdict, count in sequence:
            proc=subprocess.run(['bash',lane,verb,'a030101',*args],env=env|{'FAKE_VERDICT':verdict},cwd=host,capture_output=True,text=True,timeout=120)
            assert proc.returncode==0,(state,verb,proc.stdout[-1300:],proc.stderr[-1000:])
            flights=re.findall(r'^FLIGHT (\S+) attempt=(\d+)$',proc.stdout,re.M)
            assert len(flights)==count,(state,verb,proc.stdout[-1600:],proc.stderr[-800:])
            code='0' if active else '64'
            assert proc.stdout.splitlines().count('RUNNER_EXIT='+code)==count,(state,proc.stdout[-1600:])
            for flight,attempt in flights:
                path=runs/flight/('attempt-'+attempt)
                if active:
                    assert re.fullmatch('[0-9a-f]{24}',flight)
                    status=json.loads((path/'status.json').read_bytes())
                    assert status['status']==status['reason_code']=='COMPLETE' and status['flight_id']==flight
                    assert status['attempt']==int(attempt) and (path/'result.json').is_file() and (path/'completion.sentinel').is_file()
                    target=Path(status['work_target']).name
                    assert target in (['review-arch','review-qual','review-tests'] if verb=='review' else ['lane'])
                else:
                    assert not (path/'status.json').exists() and 'must be exactly 24 lowercase hexadecimal characters' in proc.stderr
                    target=None
                rows.append(dict(verb=verb,flight=flight,attempt=int(attempt),target=target,runner=int(code)))
        rec=dict(rows=rows)
        if active:
            shown=call('bash',lane,'verdicts','a030101',cwd=host,env=env).decode()
            assert 'attempt-11 revise' in shown and shown.count('attempt-1 approve')==3,shown
            # The direct documented operator is usable without invoking the original lane wrapper.
            ctx=env|dict(lane='a030101',role='probe',brief=str(brief),worktree=str(trees['lane']),FAKE_VERDICT='propose')
            direct=subprocess.run(['bash','-c',public],env=ctx,cwd=host,capture_output=True,text=True)
            assert direct.returncode==0 and 'attempt=12' in direct.stdout and 'RUNNER_EXIT=0' in direct.stdout,(direct.stdout,direct.stderr)
            failure=subprocess.run(['bash',lane,'probe','a030101',brief],env=env|{'FAKE_MODE':'missing_sentinel'},cwd=host,capture_output=True,text=True)
            assert failure.returncode==3 and 'RUNNER_EXIT=1' in failure.stdout,(failure.stdout,failure.stderr)
            failed_review=subprocess.run(['bash',lane,'review','a030101','8247',brief],cwd=host,
                env=env|dict(REJECT_REVIEW_WORKTREE=str(trees['review-qual']),FAKE_VERDICT='approve'),
                capture_output=True,text=True,timeout=120)
            lines=failed_review.stdout.splitlines()
            assert failed_review.returncode==3 and [line for line in lines if line.startswith('RUNNER_EXIT=')]==['RUNNER_EXIT=0','RUNNER_EXIT=1'],(lines,failed_review.stderr)
            rec.update(verdicts=shown,direct_attempt=12,missing_sentinel=failure.returncode,middle_review_failure=failed_review.returncode)
        observed[state]=rec
        print(state,len(rows),flush=True)
assert observed['original']==observed['withdrawn'] and observed['selected']==observed['restored']
out.write_text(json.dumps(dict(head=binding['head'],source=binding['release']['source'],states=observed),indent=2)+'\n')
