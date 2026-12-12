"""Exercise the installed land.sh, its gate and Git publication, and both merge waits."""
from hashlib import sha256
from pathlib import Path
import json, os, shutil, subprocess, sys, tempfile
HERE=Path(__file__).resolve().parent
repo='the-omega-institute/trureturing'
entry='tools/scripts/agent/land.sh'
def write(root,name,data):
    file=root/name;file.parent.mkdir(parents=True,exist_ok=True);file.write_bytes(data)
def git(root,*args):
    return subprocess.check_output(['git','-C',root,*map(str,args)],text=True).strip()
def execute(host, archive, receipts, *, rehearsal=False, released_operator=None):
    receipts.mkdir(exist_ok=True,parents=True)
    def run(command,at,env,name,stdin=None):
        done=subprocess.run(command,cwd=at,env=env,input=stdin,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        write(receipts,name+'.stdout',done.stdout);write(receipts,name+'.stderr',done.stderr)
        return done
    with tempfile.TemporaryDirectory(prefix='landing-',dir=receipts) as tmp:
        work=Path(tmp).resolve();remote=work/'remote.git';main=work/'main';lane=work/'linked lane'
        main.mkdir();git(main,'init','--bare','--quiet',remote);git(main,'init','-q','-b','dev')
        git(main,'config','user.name','Landing integration');git(main,'config','user.email','landing@example.invalid')
        env=os.environ.copy()
        env.update(PYTHONDONTWRITEBYTECODE='1',GIT_CONFIG_GLOBAL=os.devnull,GIT_CONFIG_NOSYSTEM='1',WORKTREE_AGENT_ID='codex:landing-fixture',
                   MISE_TRUSTED_CONFIG_PATHS=str(work),MISE_CEILING_PATHS=str(work.parent),MISE_YES='1')
        for name in ('.github/scripts/install-tools.py','Meta/tools-release.json','lean-report-inputs.json','Directory.Build.props','Directory.Packages.props','global.json'):
            write(main,name,(host/name).read_bytes())
        if not rehearsal:
            for name in ('Meta/landing-pr/mise.toml','Meta/landing-pr/source/mise.toml'):
                write(main,name,(host/name).read_bytes())
        config=json.loads((host/'.chrono-harness/pr.json').read_bytes())
        durable=b'--no-deadline' in (released_operator.read_bytes() if released_operator else b'')
        if not durable and not rehearsal:
            import tarfile
            with tarfile.open(archive) as tar:
                durable=b'--no-deadline' in tar.extractfile(entry).read()
        config['watch_timeout_seconds']=1 if durable else 45
        # Only the GitHub transport has a tape. Both reads run the selected chrono-pr.
        tape=work/'gh';config['gh']=str(tape)
        write(main,'.chrono-harness/pr.json',(json.dumps(config)+'\n').encode())
        counter=work/'calls.jsonl'
        tape.write_text('#!'+sys.executable+'\n'+'''from pathlib import Path
import json,sys
p=Path(__file__).parent
key=sys.argv[1:]
args=['api','repos/the-omega-institute/trureturing/pulls/']
assert len(key)==2 and key[0]==args[0] and key[1].startswith(args[1]),key
num=int(key[1].removeprefix(args[1])); assert num in (701,702)
counter=p/'calls.jsonl'
past=counter.read_text().splitlines() if counter.exists() else []
n=sum(json.loads(v)['number']==num for v in past)
scenario=(p/'scenario').read_text()
import subprocess
published = subprocess.check_output(['git','--git-dir',p/'remote.git','rev-parse','refs/heads/lane/governance/test-land'],text=True).strip() if num==702 else '3'*40
observed = '3'*40 if scenario=='stale' and num==702 else published
merged=n>0 if num==701 else True
if scenario=='closed' and num==702: merged=False
state='closed' if merged or (num==702 and scenario=='closed') else 'open'
pr={'number':num,'state':state,'merged':merged,'base':{'ref':'dev','repo':{'full_name':'the-omega-institute/trureturing'}},'head':{'sha':observed},'merge_commit_sha':('4'*40 if merged else '5'*40)}
with counter.open('a') as out: out.write(json.dumps({'number':num,'state':state,'merged':merged})+'\\n')
print(json.dumps(pr))
''');tape.chmod(0o755)
        write(main,'.gitignore',b'/tools/\n/build/\n')
        write(main,'Makefile',b'gate:\n\t@test "$$(git rev-parse refs/remotes/origin/dev)" = "$(BASE)"\n\t@echo $(BASE)\npr-open:\n\t@test "$$(git rev-parse HEAD)" = "$$(git ls-remote origin refs/heads/$(HEAD) | cut -f1)"\n\t@echo pr=702\n')
        write(main,'sample.txt',b'original\n')
        git(main,'add','.');git(main,'commit','-qm','Register the landing fixture')
        base=git(main,'rev-parse','HEAD');git(main,'remote','add','origin',remote);git(main,'push','-q','origin','dev')
        branch='lane/governance/test-land'
        git(main,'worktree','add','--quiet','-b',branch,lane,'dev')
        if rehearsal:
            source=Path(os.environ['LAND_REHEARSAL_INSTALLED'])
            assert (source/'tools/.release-sha256').read_text().strip()==sha256(archive.read_bytes()).hexdigest()
            subprocess.run(['cp','-cR',source/'tools',lane/'tools'],check=True)
        else:
            install=run([sys.executable,'-I','-B',lane/'.github/scripts/install-tools.py','--archive-only','--archive',archive],lane,env,'install')
            assert install.returncode==0,install.stderr[-1400:]
        sha=sha256(archive.read_bytes()).hexdigest();assert (lane/'tools/.release-sha256').read_text().strip()==sha
        if rehearsal:
            shutil.copy2(Path(os.environ['LAND_REHEARSAL_OPERATOR']),lane/entry)
            bindir=work/'bin';bindir.mkdir()
            sel=bindir/'mise'
            sel.write_text('#!/bin/sh\nwhile [ "$1" != "--" ]; do shift; done\nshift\nexec "$@"\n');sel.chmod(0o755)
            (bindir/'chrono-pr').symlink_to(Path(os.environ['LAND_REHEARSAL_PROVIDER']))
            (bindir/'dotnet').symlink_to(shutil.which('true'))
            env['PATH']=str(bindir)+os.pathsep+env['PATH']
        operator=lane/entry
        if released_operator is not None:
            assert not rehearsal
            driver=work/'released-caller'
            operator=driver/entry
            operator.parent.mkdir(parents=True)
            operator.write_bytes(released_operator.read_bytes())
            (driver/'tools/scripts/worktree').symlink_to(lane/'tools/scripts/worktree',target_is_directory=True)
        msg=work/'landing.msg';msg.write_text('Checkpoint the research result\n')
        notice=json.dumps({'action':'closed','repository':{'full_name':repo},'pull_request':{'number':701,'head':{'sha':'3'*40},'updated_at':'2026-12-12T04:00:00Z'}}).encode()+b'\n'
        if durable:
            # Make the first canonical read finish after the host's one-second budget.
            # Returning a terminal event after this transition previously stopped the PR.
            txt=tape.read_text();needle="scenario=(p/'scenario').read_text()"
            assert txt.count(needle)==1
            tape.write_text(txt.replace(needle,needle+"\nif num==701 and n==0:\n import time\n time.sleep(1.4)"))
        proved={}
        for scenario,code in [('merged',0),('closed',1),('stale',4)]:
            (work/'scenario').write_text(scenario);counter.unlink(missing_ok=True)
            (lane/'sample.txt').write_text(scenario+'\n')
            done=run(['bash',operator,lane,branch,msg,'--wait-pr','701'],lane,env,scenario,notice)
            assert done.returncode==code,(scenario,done.returncode,done.stdout[-1400:],done.stderr[-1800:])
            stdout=done.stdout.decode().splitlines()
            markers=['WAITED_PR=701','GATE_EXIT=0','PROPEN_EXIT=0','PHASE1_PR=702']
            assert [stdout.index(tag) for tag in markers]==sorted(stdout.index(tag) for tag in markers)
            assert ('PHASE1_MERGED' in stdout)==(code==0)
            calls=[json.loads(s) for s in counter.read_text().splitlines()]
            assert [(x['number'],x['state']) for x in calls]==[(701,'open'),(701,'closed'),(702,'closed')]
            head=git(lane,'rev-parse','HEAD');assert git(remote,'rev-parse','refs/heads/'+branch)==head
            assert git(remote,'show',head+':sample.txt')==scenario
            assert (lane/'build/land-logs/flights/landing-gate.log').is_file()
            report,=[json.loads(line) for line in done.stderr.splitlines() if line.startswith(b'{') and json.loads(line).get('pr')==702]
            if code==4:
                assert report['expected_head']==head and report['observed_head']!=head and report['outcome']=='stale'
            else:
                assert report['expected_head']==report['observed_head']==head
            proved[scenario]=dict(reported_head=report['observed_head'],expected_head=report['expected_head'], exit=code,markers=[s for s in stdout if s in markers+['PHASE1_MERGED']],calls=calls,checkpoint=head)
        receipt=dict(rehearsal=rehearsal,checked_after_host_deadline=durable,archive=sha,operator=sha256(operator.read_bytes()).hexdigest(),git_base=base,observations=proved)
        write(receipts,'business.json',(json.dumps(receipt,indent=2)+'\n').encode())
        return receipt
if __name__=='__main__':
    execute(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve(),rehearsal='--rehearse' in sys.argv[4:])
