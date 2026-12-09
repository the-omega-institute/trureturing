"""Exercise the released CLI in the existing restore action with the two host configurations."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys
here=Path(__file__).resolve().parent
root=Path.cwd();cfg=json.loads((here/'selection.json').read_bytes())
subject=os.environ['SHARD_SUBJECT']
evidence=Path(os.environ['RUNNER_TEMP'])/'actions-shard-identity-evidence'; evidence.mkdir()
original=root/'tools/scripts/worktree/lean_actions_shards.py'; entry=root/cfg['entry']; profile=root/cfg['profile']; pin=root/'Meta/tools-release.json'
env=os.environ.copy()
env.update(GITHUB_WORKSPACE=str(root),INPUT_OPERATION='restore',INPUT_STATE='complete',MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_ACTIVATE_AGGRESSIVE='1',MISE_YES='1',PYTHONDONTWRITEBYTECODE='1',LEAN_SRC_PATH=str(evidence/'lookup-namespace'))
env['INPUT_REQUIRE-COMPLETE']='true'
summary={}
def run(label,argv,expected,opts=None):
    filename=evidence/(label+'.stdout');error=evidence/(label+'.stderr')
    with filename.open('wb') as out,error.open('wb') as err:
        rc=subprocess.run(argv,env=env if opts is None else opts,cwd=root,stdout=out,stderr=err,timeout=420).returncode
    summary[label]={'exit':rc,'stdout':hashlib.sha256(filename.read_bytes()).hexdigest(),'stderr':hashlib.sha256(error.read_bytes()).hexdigest()}
    if rc!=expected:raise RuntimeError((label,rc,filename.read_text(errors='replace')[-900:],error.read_text(errors='replace')[-1600:]))
    return filename.read_bytes()
def system(*argv):subprocess.run(argv,cwd=root,env=env,check=True)
def git(*args):return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
assert git('rev-parse','HEAD')==cfg[subject] and git('rev-parse','HEAD^{tree}')==cfg['trees'][cfg[subject]]
clean=subject=='retired';assert pin.exists()!=clean and not (root/'tools').exists()
# This exact source is the one Lake resolves before the sharded release handoff.
details,=[d for d in json.loads((root/'Reg/lake-manifest.json').read_bytes())['packages'] if d['name']=='leanInspectorInterface']
package=root/'.lake/packages'/details['name'];package.parent.mkdir(parents=True,exist_ok=True)
system('git','init','--quiet',package)
system('git','-C',package,'remote','add','origin',details['url'])
system('git','-C',package,'fetch','--quiet','--depth=1','origin',details['rev'])
system('git','-C',package,'checkout','--quiet','--detach',details['rev'])
reg=root/'.config/mise/conf.d'
regenv=env|dict(MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(reg.parent))
subprocess.run(['mise','-q','-C',reg,'install','http:trureturing-interface-inventory'],cwd=root,env=regenv,check=True)
old_entry=entry.with_name('run-historical.mjs');old_entry.write_bytes((here/'historical-run.mjs').read_bytes())
action=['node',str(entry),'restore'];prior_action=['node',str(old_entry),'restore']
identity=['mise','-q','-C',str(profile.parent),'exec','http:trureturing-compiler-cache','--','trureturing-compiler-cache','actions-shard-identity',str(root),'complete']
try:
    if clean:
        run('original-action',prior_action,1)
        assert b'lean_actions_shards.py' in (evidence/'original-action.stderr').read_bytes()
    else:
        cfgpin=json.loads(pin.read_bytes());assert cfgpin==cfg['original_pin']
        archive=Path(env['RUNNER_TEMP'])/'trureturing-tools.tar.gz'
        system('gh','release','download',cfgpin['version'],'-R','the-omega-institute/trureturing-tools','-p',archive.name,'--output',archive)
        assert hashlib.sha256(archive.read_bytes()).hexdigest()==cfgpin['sha256']
        system('tar','xzf',archive)
        old=json.loads(run('original-identity',['python3','-B',str(original),'identity','--state','complete'],0))
        assert b'no compatible index was found' in run('original-action',prior_action,0)
    expected=json.loads(run('released-identity',identity,0))
    assert expected['owner']==dict(commit=cfg[subject],ref=env['GITHUB_REF'],run=env['GITHUB_RUN_ID'],attempt=env['GITHUB_RUN_ATTEMPT'])
    if not clean:assert old==expected
    assert b'no compatible index was found' in run('selected-action',action,0)
    assert not clean or not original.exists()
    selected=profile.read_bytes()
    try:
        profile.write_bytes((here/'previous.toml').read_bytes())
        run('previous-release-action',action,1)
    finally:profile.write_bytes(selected)
    assert json.loads(run('restored-identity',identity,0))==expected
    assert b'no compatible index was found' in run('restored-action',action,0)
    assert not clean or not pin.exists()
    result={'subject':subject,'sha':cfg[subject],'tree':cfg['trees'][cfg[subject]],'release':cfg['release'],'summary':summary,'identity':expected}
    (evidence/'accepted.json').write_text(json.dumps(result,indent=2)+'\n')
finally:
    old_entry.unlink()
    (evidence/'measurements.json').write_text(json.dumps(summary,indent=2)+'\n')
