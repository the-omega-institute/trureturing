"""Exercise the released Make report on one ordinary registered module."""
import hashlib,json,os,platform,shutil,subprocess,tempfile
from pathlib import Path
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
c=json.loads(os.environ['WORKSPACE_REFS'])
target='D5.S0.Conventions.TotalCode'
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def switch(name):
    git('switch','--quiet','--detach',c[name]);assert git('rev-parse','HEAD')==c[name]
    assert not Path('Meta/tools-release.json').exists()
def make(entry,env,label):
    result=subprocess.run(['make',entry,'LEAN_TARGETS='+target],env=env,capture_output=True)
    (out/(label+'.out')).write_bytes(result.stdout)
    (out/(label+'.err')).write_bytes(result.stderr)
    if result.returncode:
        print(result.stderr.decode(errors='replace')[-4500:],flush=True)
    return result
def digest_binding(label):
    profile=Path('Meta/scoped-report-workspace')
    path=Path(subprocess.check_output(['mise','-q','-C',profile,'exec','http:trureturing-compiled-judge-runtime','--','sh','-c','command -v trureturing-compiled-judge-runtime'],text=True).strip())
    key='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
    actual=c['checks'][key]['previous' if label=='rollback' else 'binary'][2]
    assert sha(path)==actual
    return actual
env=dict(os.environ,FULL_BUILD='0',LEAN_NUM_THREADS='1',STRATALINT_CACHE_WRITES='false',STRATALINT_ACCEPT_COLD_BUILD='1')
wrapper=out/'observer';wrapper.mkdir()
# Bash receives the supervisor command through its normal entry point. Observe its
# actual argv at process startup without changing the executable, arguments or exit.
observe=wrapper/'startup.sh'
observe.write_text('''case "$0" in
  *tools/scripts/report/report-supervisor.sh)
    python3 -I -B -c 'import json,os,sys; open(os.environ["REPORT_DISPATCH_TRACE"],"a").write(json.dumps(sys.argv[1:])+"\\n")' "$@"
    ;;
esac
''')
work=out/'measure';work.mkdir()
report=work/'report.json'
env.update(BASH_ENV=str(observe),LEAN_REPORT=str(report),STRATALINT_LEAN_REPORT_LOG_DIR=str(work/'logs'))
assert not (root/'tools').exists()
rows={}
for name,rev,driver in [('default','retired',None),('lake','retired','lake'),('direct','retired','direct'),
                        ('rollback','rollback','lake'),('restored','restored','lake'),
                        ('empty','retired',''),('unknown','retired','unknown')]:
    switch(rev)
    identity=digest_binding(name)
    trace=out/(name+'-dispatch.jsonl');env['REPORT_DISPATCH_TRACE']=str(trace)
    env.pop('STRATALINT_SCOPED_REPORT_DRIVER',None)
    for p in work.glob('report.json*'):
        if p.is_file():p.unlink()
    if (work/'logs').is_dir():shutil.rmtree(work/'logs')
    if driver is not None:env['STRATALINT_SCOPED_REPORT_DRIVER']=driver
    assert make('lean-report-prepare',env,name+'-prepare').returncode==0
    result=make('lean-report-scoped',env,name)
    assert trace.exists()
    inv=[json.loads(line) for line in trace.read_text().splitlines()]
    calls=[argv[argv.index('--')+1:] for argv in inv if '--' in argv and '--role' in argv and 'lean-producer' in argv]
    command,=calls;prefix=['trureturing-lean-report'] if name in ('default','rollback') else ['python3','-B','tools/lean-inspector/scoped.py']
    assert command[:len(prefix)]==prefix and command[len(prefix):len(prefix)+5]==['produce','--repository','.','--targets',target],command
    if name in ('empty','unknown'):
        assert result.returncode and b'STRATALINT_SCOPED_REPORT_DRIVER must be lake or direct' in result.stderr and not report.exists()
        products={}
    else:
        assert result.returncode==0 and report.is_file()
        products={s:sha(Path(str(report)+s)) for s in ('','.sha256','.input.attestation','.provenance.json','.materials.zip')}
        assert json.loads(report.read_bytes())
    rows[name]=dict(pin=identity,driver=driver,revision=c[rev],command=command,exit=result.returncode,products=products)
    (out/'results.json').write_text(json.dumps(dict(platform=platform.system(),refs=c,rows=rows),indent=2)+'\n')
    assert not Path('tools/.release-sha256').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
assert rows['lake']['products']==rows['restored']['products']
assert rows['direct']['products']['']==rows['lake']['products']['']
