from pathlib import Path
import hashlib,json,os,platform,subprocess,tomllib
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';out.mkdir(exist_ok=True)
keys=('base','head','retired','rollback')
refs={k:os.environ['HOST_'+k.upper()] for k in keys}
c=json.loads(os.environ['HISTORY_CANDIDATE'])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def clean(label):git('switch','--quiet','--detach',refs[label]);assert not git('status','--porcelain')
def tool(profile,name):
    args=['mise','-q','-C',profile]
    subprocess.run([*args,'install','http:'+name],check=True)
    return subprocess.check_output([*args,'which',name,'--tool','http:'+name],text=True).strip()
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(root),'MISE_CEILING_PATHS':str(root.parent),'DOTNET_EnableDiagnostics':'0'}
os.environ.update(env)
paths=out/'changed';paths.write_bytes(b'Meta/tools-release.json\0')
rows={}
cpu='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
def run(label,exe,args):
    res=subprocess.run([exe,*args],env=env,capture_output=True)
    (out/(label+'.out')).write_bytes(res.stdout);(out/(label+'.err')).write_bytes(res.stderr)
    diags=[l for l in res.stderr.decode().splitlines() if l.startswith('INFRASTRUCTURE_FAILURE ')]
    phases=[json.loads(l).get('stage') for l in res.stderr.decode().splitlines() if l.startswith('{"event":"gate_stage_timing"') and '"status":"passed"' in l]
    rows[label]=dict(exit=res.returncode,output=hashlib.sha256(res.stdout).hexdigest(),diagnostics=diags,passed=phases)
    print(label,res.returncode,[line[:220] for line in diags[-1:]],flush=True)
    (out/'results.json').write_text(json.dumps(dict(refs=refs,platform=platform.system(),rows=rows),indent=2)+'\n')
for state in ('retired','rollback'):
    clean(state)
    for path,digest in c['protected_sha256'].items():assert sha(root/path)==digest
    assert not Path('Meta/tools-release.json').exists() and not Path('tools/.release-sha256').exists()
    assert not list(Path('build/tools-releases').glob('*.tar.gz'))
    admission=tool('Meta/current-admission','trureturing-admission');scribe=subprocess.check_output(['mise','-q','-C','Meta/local-gate','exec','http:trureturing-scribe-lean-inputs','--','sh','-c','command -v trureturing-scribe'],text=True).strip()
    assert sha(Path(admission))==c['native'][cpu]['executable_sha256' if state=='retired' else 'previous_executable_sha256']
    env['TRURETURING_SCRIBE_PROJECTION']=scribe
    run(state+'-source',admission,['check-source','--current','--protected-base',refs['head']])
    run(state+'-current',admission,['check-current','--changed-paths-from',str(paths),'--scope-base',refs['head']])
    run(state+'-authority',admission,['gate-authority','--check'])
    assert rows[state+'-authority']['exit']==0
    if state=='retired':
        assert rows[state+'-source']['exit']==0
        assert json.loads((out/(state+'-source.out')).read_bytes())['executed']==['SL-003','SL-015']
        wrong=out/'incorrect-changed-paths';wrong.write_bytes(b'')
        run('wrong-manifest',admission,['check-current','--changed-paths-from',str(wrong),'--scope-base',refs['head']])
        assert rows['wrong-manifest']['exit']==2
        assert rows['wrong-manifest']['diagnostics']==['INFRASTRUCTURE_FAILURE changed-path manifest differs from the protected-base delta']
    else:
        assert all(any(c['archived_pin']+'.tar.gz' in msg for msg in rows[state+'-'+op]['diagnostics']) for op in ['source','current'])
assert rows['retired-authority']['output']==rows['rollback-authority']['output']

old_admission=admission
clean('retired')
assert not list(Path('build/tools-releases').glob('*.tar.gz')) and not Path('Meta/tools-release.json').exists()
restored_admission=tool('Meta/current-admission','trureturing-admission')
for op,args in [('source',['check-source','--current','--protected-base',refs['head']]),('current',['check-current','--changed-paths-from',str(paths),'--scope-base',refs['head']]),('authority',['gate-authority','--check'])]:
    run('restored-'+op,restored_admission,args)
    for key in ('exit','output','diagnostics'):
        assert rows['restored-'+op][key]==rows['retired-'+op][key]
    assert all(c['archived_pin'] + '.tar.gz' not in error for error in rows['restored-'+op]['diagnostics'])
admission=old_admission

clean('head')
assert Path('Meta/tools-release.json').is_file()
subprocess.run(['make','install-tools'],check=True)
archive=Path('build/tools-releases')/(c['archived_pin']+'.tar.gz');assert sha(archive)==c['archived_pin']
Path('tools').rename(out.parent/'historical-tools')
clean('retired')
for op,args in [('source',['check-source','--current','--protected-base',refs['head']]),('current',['check-current','--changed-paths-from',str(paths),'--scope-base',refs['head']])]:
    run('archived-'+op,admission,args)
    for key in ('exit','output','diagnostics'):
        assert rows['archived-'+op][key]==rows['retired-'+op][key],(op,key)
