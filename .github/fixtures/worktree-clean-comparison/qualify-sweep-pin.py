"""Exercise the explicit Make recipe and a one-component rollback on disposable Git trees."""
import functools
import hashlib
import http.server
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import tempfile
import threading
import tomllib

area = Path(__file__).resolve().parent
profile = '.config/mise/conf.d/chrono-worktree.toml'
platform_key = {('Darwin','arm64'): 'macos-arm64',('Linux','x86_64'): 'linux-x64'}[(platform.system(),platform.machine())]
anchor = 'refs/remotes/origin/dev'

def git(host,*args,env=None):
    return subprocess.check_output(['git','-C',host,*args],env=env).decode().rstrip('\n')

def commit(host,message):
    git(host,'add','-f','.')
    git(host,'commit','-qm',message)
    return git(host,'rev-parse','HEAD')

def measure(repo, host_base, pin, edition):
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP',str(area))) as scratch:
        root = Path(scratch).resolve()
        host = root/'main'
        host.mkdir()
        env = os.environ | dict(MISE_CEILING_PATHS=str(root),MISE_TRUSTED_CONFIG_PATHS=str(root),WORKTREE_AGENT_ID='codex:sweep-preview')
        for key in ['MAKEFLAGS','MFLAGS','WORKTREE_CLEANUP','BASE','FORCE','NAMES']:
            env.pop(key,None)
        names = [profile,'.gitignore','Makefile','.chrono-harness/worktree.json','.chrono-harness/worktree-maintenance.json']
        for name in names:
            path = host/name
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_bytes(subprocess.check_output(['git','-C',repo,'show',host_base+':'+name]))
        make = host/'Makefile'
        text = make.read_text()
        old = 'worktree-clean worktree-remove: | install-tools'
        legacy = next(line for line in text.splitlines() if line.startswith('worktree_sweep = /bin/bash'))
        ordinary = next(line for line in text.splitlines() if line.startswith('worktree_sweep = mise'))
        opt = '--base "$$WORKTREE_CLEAN_BASE"'
        assert text.count(old)==text.count(legacy)==ordinary.count(opt)==1
        make.write_text(text.replace(old,'worktree-remove: | install-tools').replace(legacy,ordinary.replace(opt,'--base '+anchor+' --report-base "$$WORKTREE_CLEAN_BASE"')))
        previous = (host/profile).read_bytes()
        git(host,'init','-qb','dev')
        for key,value in [('user.name','Fixture'),('user.email','fixture@example.org'),('core.hooksPath','/dev/null')]:
            git(host,'config',key,value)
        commit(host,'Preserve the host caller with the previous Worktree pin')
        (host/profile).write_bytes(pin)
        selected = commit(host,'Select the new Worktree pin')
        (host/profile).write_bytes(previous)
        withdrawn = commit(host,'Roll back the Worktree pin')
        (host/profile).write_bytes(pin)
        restored = commit(host,'Restore the new Worktree pin')
        assert git(host,'rev-parse',selected+'^{tree}')==git(host,'rev-parse',restored+'^{tree}')
        assert git(host,'diff','--name-only',selected,withdrawn).splitlines()==[profile]
        tabs = {}
        for mode,sha in [('selected',selected),('withdrawn',withdrawn),('restored',restored)]:
            git(host,'checkout','-q','--detach',sha)
            subprocess.run(['mise','install','http:chrono-worktree'],check=True,cwd=host,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            exe = Path(subprocess.check_output(['mise','which','chrono-worktree','--tool','http:chrono-worktree'],cwd=host,env=env,text=True).strip())
            cfg = tomllib.loads((host/profile).read_text())['tools']['http:chrono-worktree']
            with exe.open('rb') as stream:
                binary = hashlib.file_digest(stream,'sha256').hexdigest()
            assert cfg['platforms'][platform_key]['checksum']=='sha256:'+binary
            cases = {}
            for case,label in [('unknown-label','refs/heads/absent-label'),('missing-anchor','HEAD'),('empty-label',''),('default',None)]:
                if case=='missing-anchor':
                    git(host,'update-ref','-d',anchor)
                else:
                    git(host,'update-ref',anchor,sha)
                old_dates = dict(GIT_AUTHOR_DATE='2001-01-01T00:00:00Z',GIT_COMMITTER_DATE='2001-01-01T00:00:00Z')
                old_commit = git(host,'commit-tree',sha+'^{tree}','-p',sha,'-m','Old registration',env=env|old_dates)
                for name,rev in [('recent',sha),('stale',old_commit)]:
                    branch = 'lane/governance/'+mode+'-'+case+'-'+name
                    git(host,'worktree','add','-qb',branch,root/name,rev)
                refs = git(host,'for-each-ref','--format=%(refname) %(objectname)')
                argv = ['make','--no-print-directory','worktree-clean','WORKTREE_CLEANUP=legacy']
                if label is not None:
                    argv.append('BASE='+label)
                run = subprocess.run(argv,cwd=host,env=env,capture_output=True,text=True,timeout=120)
                events = [json.loads(line) for line in run.stdout.splitlines() if line.startswith('{')]
                summary, = [v for v in events if v.get('event')=='clean_lanes_summary']
                ok = mode!='withdrawn' and case in ('default','unknown-label')
                assert run.returncode==(0 if ok else 2),(mode,case,run.returncode,run.stderr)
                assert summary['item_count']==(2 if ok else 0) and summary['base_revision']==('origin/dev' if label is None else label)
                assert summary['status']==('succeeded' if ok else 'failed'),summary
                assert refs==git(host,'for-each-ref','--format=%(refname) %(objectname)')
                registry = git(host,'worktree','list','--porcelain').splitlines()
                assert ('worktree '+str(root/'recent')) in registry and (root/'recent').is_dir()
                assert (('worktree '+str(root/'stale')) in registry)==(not ok) and (root/'stale').exists()==(not ok)
                assert not any((host/p).exists() for p in ('Meta/tools-release.json','tools/.release-sha256','build/tools-releases'))
                normalized = lambda s: s.replace(str(root),'$FIXTURE')
                cases[case] = dict(argv=argv,exit=run.returncode,summary=json.loads(normalized(json.dumps(summary))),
                                   stdout=normalized(run.stdout),stderr=normalized(run.stderr),refs_preserved=True)
                for name in ('recent','stale'):
                    if (root/name).exists():
                        git(host,'worktree','remove','--',root/name)
            tabs[mode] = dict(commit=sha,version=cfg['version'],binary=binary,cases=cases)
        assert tabs['selected']['binary']==tabs['restored']['binary']!=tabs['withdrawn']['binary']
        return dict(host_base=host_base,rehearsal=True,edition=edition,platform=platform_key,changed_pin=profile,
                    recipe=ordinary.replace(opt,'--base '+anchor+' --report-base "$$WORKTREE_CLEAN_BASE"'),trials=tabs)

def main():
    if sys.argv[1:2]==['--hosted']:
        repo, base, pin_path, result_path = sys.argv[2:]
        dest = Path(result_path)
        pin = Path(pin_path).read_bytes()
        edition = tomllib.loads(pin.decode())['tools']['http:chrono-worktree']['version']
        receipt = measure(repo,base,pin,'v'+edition)
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_text(json.dumps(receipt,indent=2)+'\n')
        print(dest,flush=True)
        return
    helpers = runpy.run_path(str(area.parent/'host-consumer.py'))
    repo = helpers['project']
    base = json.loads((area/'base-input/candidate.json').read_bytes())['base']
    if sys.argv[1:]==['--local']:
        exe = area/'target/debug/chrono-worktree'
        digest = helpers['sha'](exe)
        class Handler(http.server.SimpleHTTPRequestHandler):
            def log_message(self,*args):
                pass
        with http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(Handler,directory=exe.parent)) as service:
            threading.Thread(target=service.serve_forever,daemon=True).start()
            pin = f'[tools."http:chrono-worktree"]\nversion = "0.1.27-local.{digest[:16]}"\nbin = "chrono-worktree"\n[tools."http:chrono-worktree".platforms.{platform_key}]\nurl = "http://127.0.0.1:{service.server_port}/chrono-worktree"\nchecksum = "sha256:{digest}"\n'
            try:
                receipt = measure(repo,base,pin.encode(),'local')
            finally:
                service.shutdown()
        dest = area/'make-source-rollback.json'
    else:
        assert not sys.argv[1:]
        release = helpers['release']('explicit-sweep-preview-')
        receipt = measure(repo,base,helpers['toolpin'](release).encode(),release['tag'])
        receipt['release'] = release
        dest = area/'make-release-rollback.json'
    helpers['save'](dest,receipt)
    print(dest,flush=True)

if __name__=='__main__':
    main()
