from pathlib import Path
import hashlib,json,os,platform,runpy,shutil,subprocess,sys,tarfile,tempfile,tomllib,types,urllib.request
fixture=Path(__file__).resolve().parent;cwd=Path.cwd()
c=json.loads((fixture/'config.json').read_bytes());temp=Path(os.environ['RUNNER_TEMP'])
dest=temp/'corrected-caller-evidence';dest.mkdir(exist_ok=True)
assets=temp/'verified-archives';assets.mkdir()
def git(*args):return subprocess.check_output(['git',*args],cwd=cwd)
def get(rev,f):return git('show',rev+':'+f)
def write(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
platform_key=('macos' if sys.platform=='darwin' else 'linux')+'-'+('arm64' if platform.machine() in ('arm64','aarch64') else 'x64')
rust_check=[]
for variant,rev in [('candidate',c['head']),('rollback',c['rollback'])]:
 p=tomllib.loads(get(rev,c['profile']).decode())['tools']['http:trureturing-report-supervisor']['platforms'][platform_key]
 with urllib.request.urlopen(p['url'],timeout=120) as f:data=f.read(30*1024*1024)
 sha=hashlib.sha256(data).hexdigest();assert p['checksum']=='sha256:'+sha
 archive=assets/(sha+'.tar.gz');archive.write_bytes(data)
 if variant=='candidate':
    with tarfile.open(archive) as t:
        sh=t.extractfile('tools/scripts/report/report-supervisor.sh').read()
        assert b'STATUS_OVERRIDES=("$3" "$4")' in sh and b'--worker-status' not in sh
    for timeout in (False,True):
      for withdrawal in ('unlink','chmod'):
        with tempfile.TemporaryDirectory(dir=temp) as blank:
          root=Path(blank);pkg=root/'pkg';pkg.mkdir()
          with tarfile.open(archive) as t:t.extractall(pkg,filter='data')
          exe=pkg/'trureturing-report-supervisor';work=root/'host';work.mkdir()
          child='import pathlib,sys,time; p=pathlib.Path(sys.argv[1]); p.unlink() if sys.argv[2]=="unlink" else p.chmod(0o600); time.sleep(30 if sys.argv[3]=="timeout" else 0); sys.exit(37)'
          env={k:v for k,v in os.environ.items() if k not in ('PREFLIGHT_DEADLINE_AT','BASH_ENV')}
          env.update({'STRATALINT_BUILD_TIMEOUT_SECONDS':'2' if timeout else '60','TMPDIR':str(root)})
          q=subprocess.run([exe,'--host-root',work,'--role','lean-release-build','--',sys.executable,'-c',child,exe,withdrawal,'timeout' if timeout else 'normal'],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=35)
          assert q.returncode==(124 if timeout else 37),(q.returncode,q.stdout[-700:])
          removed=not exe.exists() if withdrawal=='unlink' else (exe.stat().st_mode&0o111)==0
          assert removed,'worker did not make the installed executable unavailable'
          rust_check.append(dict(operation=withdrawal,worker_withdrew_binary=removed,timeout=timeout,exit=q.returncode))
write(dest/'withdrawal.json',rust_check)
flow=runpy.run_path(str(fixture/'caller-flow.py'));helpers=runpy.run_path(str(fixture/'live-contract.py'))
args=types.SimpleNamespace(host_repo=cwd,tools_repo=cwd/'caller-tools',upstream_repo=cwd/'caller-upstream',assets=assets,helpers=helpers)
assert git('rev-parse',c['head']+'^').decode().strip()==c['base']
assert git('rev-parse',c['rollback']+'^').decode().strip()==c['head']
assert all(git('diff','--name-only',a,b).decode().splitlines()==[c['profile']] for a,b in [(c['base'],c['head']),(c['head'],c['rollback'])])
report=dict(system=platform.system(),arch=platform.machine(),lane=c['lane'],withdrawal=rust_check,refs={k:c[k] for k in ('historical','base','head','rollback')},cases={},comparisons={})
variants=[('base',c['historical']),('candidate',c['head']),('rollback',c['rollback'])]
if 'landing' in c:
    assert git('rev-parse',c['landing']+'^2').decode().strip()==c['head']
    fields=[c['profile'],'.github/actions/lean-cache-produce/action.yml','.github/actions/lean-cache-release-seed/action.yml','.github/actions/lean-compile-checkpoint/run.mjs','Makefile','Meta/tools-release.json']
    assert all(get(c['landing'],f)==get(c['head'],f) for f in fields)
    variants=[('landing',c['landing'])]
for variant,rev in variants:
    selected=c|dict(base=c['historical'],aggregate=json.loads(get(rev,'Meta/tools-release.json')))
    for role in ('producer','release'):
        for rc in (0,37):
            with tempfile.TemporaryDirectory(dir=temp) as folder:
                row=flow['case'](args,selected,rev,variant,role,rc,Path(folder))
            key=f'{variant}/{role}/{rc}';report['cases'][key]=row;write(dest/'comparison.json',report)
            print(key,row['shell_exit'],flush=True)
for role in ('producer','release'):
    for rc in (0,37):
        cases=[flow['comparison'](report['cases'][f'{v}/{role}/{rc}']) for v,rev in variants]
        assert all(value==cases[0] for value in cases);report['comparisons'][f'{role}/{rc}']=cases[0]
write(dest/'comparison.json',report)
