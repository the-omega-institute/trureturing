"""Replay a real prose adjustment through the entire research amendment command on a disposable checkout."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys
root=Path.cwd();fixture=Path(os.environ['AMEND_FIXTURE']);out=Path(os.environ['RUNNER_TEMP'])/'amend-result';out.mkdir(exist_ok=True)
revision=os.environ['AMEND_HOST'];stem='D5/S3/Analytic/Chebyshev/PositivityThreshold'
source=Path('Blueprint/'+stem+'.scribe.cs');markdown=Path('Blueprint/'+stem+'.md');lean=Path(stem+'.lean')
entry=Path('tools/scripts/agent/openproblem/op-land-amend.sh');profile=Path('Meta/research-renderer-corpus/mise.toml')
def run(*args,**kwargs):return subprocess.check_output(list(map(str,args)),**kwargs)
def git(*args):return run('git',*args).decode().strip()
def sha(x):return hashlib.sha256(x).hexdigest()
assert git('rev-parse','HEAD')==revision
git('config','user.name','Research amendment replay');git('config','user.email','research-replay@localhost')
binding=json.loads((fixture/'clean-binding.json').read_bytes())
assert not Path('tools').exists() and not Path('build/tools-releases').exists()
git('rm','--','Meta/tools-release.json')
git('commit','-qm','Withdraw the Tools pin before the research amendment')
src=Path(os.environ['RUNNER_TEMP'])/'research-script-source'
run('git','init','-q',src)
run('git','-C',src,'fetch','--quiet','--depth=1','--filter=blob:none','--no-tags','https://github.com/the-omega-institute/trureturing-tools.git',binding['source'])
assert run('git','-C',src,'rev-parse','FETCH_HEAD').decode().strip()==binding['source']
entry.parent.mkdir(parents=True,exist_ok=True)
entry.write_bytes(run('git','-C',src,'show','FETCH_HEAD:'+str(entry)));entry.chmod(0o755)
script=entry
assert sha(script.read_bytes())==os.environ['AMEND_SELECTED']==binding['selected']
baseline_src=source.read_bytes();baseline_md=markdown.read_bytes();baseline_lean=lean.read_bytes()
old=b'The question treated here is for which s';new=b'The question addressed here is for which s';assert baseline_src.count(old)==baseline_md.count(old)==1
paths=out/'scope.paths';paths.write_bytes(str(source).encode()+b'\0')
env=os.environ|{'PATHS':str(paths),'BASE':revision,'DOTNET_CLI_UI_LANGUAGE':'en-US','VSLANG':'1033'}
before=git('rev-parse','HEAD')
records={}
def invoke(name,exe,kind):
    base=git('rev-parse','HEAD');old_tree=git('rev-parse','HEAD^{tree}')
    if kind=='lean':lean.write_bytes(baseline_lean+b'\n-- guard input\n')
    else:source.write_bytes(baseline_src.replace(old,new))
    cp=subprocess.run(['bash',exe,root],env=env,capture_output=True);(out/(name+'.stdout')).write_bytes(cp.stdout);(out/(name+'.stderr')).write_bytes(cp.stderr)
    lines=cp.stdout.decode();stages={k:int(v) for k,v in re.findall(r'(EMIT1_EXIT|EMIT2_EXIT|SCRIBE_TEST_EXIT|AMEND_EXIT)=(\d+)',lines)}
    for path in re.findall(r'log=(/tmp/op-amend-[^\s]+\.log)',lines):
        (out/(name+'-'+Path(path).name)).write_bytes(Path(path).read_bytes())
    rec=dict(exit=cp.returncode,old_head=base,new_head=git('rev-parse','HEAD'),old_tree=old_tree,new_tree=git('rev-parse','HEAD^{tree}'),stages=stages,source=sha(source.read_bytes()),markdown=sha(markdown.read_bytes()))
    records[name]=rec;(out/'observed.json').write_text(json.dumps(records,indent=2)+'\n')
    if kind=='lean':
        assert cp.returncode==6 and 'AMEND_REFUSED_LEAN_CHANGED' in lines and not stages and rec['old_head']==rec['new_head'],rec
        git('restore','--',lean);return
    assert cp.returncode==0 and stages=={'EMIT1_EXIT':0,'EMIT2_EXIT':0,'SCRIBE_TEST_EXIT':(2 if kind=='rollback' else 0),'AMEND_EXIT':0},rec
    assert rec['old_head']!=rec['new_head'] and rec['new_tree']!=old_tree
    assert set(git('diff','--name-only',base,'HEAD').splitlines())=={str(source),str(markdown)}
    assert run('git','show','HEAD:'+str(source))==baseline_src.replace(old,new) and run('git','show','HEAD:'+str(markdown))==baseline_md.replace(old,new)
    assert not git('status','--porcelain')
    git('reset','--hard',base)
git('commit','--allow-empty','-qm','A controlled prose-only research deposit')
profile.parent.mkdir(parents=True,exist_ok=True);profile.write_bytes((fixture/'profile.toml').read_bytes());git('add','--',profile);git('commit','-qm','Select the issued research renderer')
invoke('selected-lean-refused',script,'lean');invoke('selected',script,'good')
profile.write_bytes((fixture/'rollback.toml').read_bytes());git('add','--',profile);git('commit','-qm','Select the previous Scribe source');invoke('rollback',script,'rollback')
profile.write_bytes((fixture/'profile.toml').read_bytes());git('add','--',profile);git('commit','-qm','Restore the released renderer');invoke('restored',script,'good')
absent_files=sorted(str(path) for path in Path('build/tools-releases').rglob('*') if path.is_file() and path.name!='install.lock')
assert not Path('Meta/tools-release.json').exists() and not Path('tools/StrataLint.Cli/StrataLint.Cli.csproj').exists() and not absent_files
for name, row in records.items():
    expected=binding['expected'][name]
    assert all(row[key]==expected[key] for key in ('source','markdown','exit','stages')), (name,row,expected)
(out/'verified.json').write_text(json.dumps(dict(revision=revision,selected=sha(script.read_bytes()),records=records,archive_files=absent_files),indent=2)+'\n')
