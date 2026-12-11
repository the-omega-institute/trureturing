"""Exercise the historical mathematical worktrees through the installed producer and the deposit table."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, os, shutil, subprocess, sys
host,previous,fixtures,out=[Path(v).resolve() for v in sys.argv[1:]]
spec=json.loads((fixtures/'binding.json').read_bytes());out.mkdir(exist_ok=True,parents=True)
profile=Path('Meta/deposit-proof-edges/mise.toml');aggregate=Path('Meta/tools-release.json')
dirname=Path('tools/scripts/agent/deposit-evidence');direct=dirname/'proof-edges.sh';shapes=dirname/'shapes.sh'
subjects=spec['subjects'];binaries={};states={}

def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def environment(stage):
    return os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host.parent),'MISE_CEILING_PATHS':str(host.parent.parent),
        'MISE_ACTIVATE_AGGRESSIVE':'1','PYTHONDONTWRITEBYTECODE':'1','WORK':str(scratch/stage/'proof-work')}|{
        'MISE_'+k+'_DIR':str(scratch/'mise'/stage/k) for k in ('DATA','CACHE','STATE','CONFIG')}

def run(stage,label,argv,cwd,env,expected=0):
    archive=out/stage;archive.mkdir(exist_ok=True,parents=True)
    stdout,stderr=[archive/(label+s) for s in ('.stdout','.stderr')]
    with stdout.open('wb') as a,stderr.open('wb') as b:
        result=subprocess.run(argv,cwd=cwd,env=env,stdout=a,stderr=b,timeout=2400)
    assert result.returncode==expected,(stage,label,result.returncode,stderr.read_bytes()[-2200:],stdout.read_bytes()[-800:])
    return stdout

def install(stage,root,pin,asset,sources):
    assert json.loads((root/aggregate).read_bytes())==pin and not (root/'tools').exists()
    archive=scratch/(stage+'.tar.gz')
    with archive.open('wb') as f:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(asset)],stdout=f,check=True)
    assert digest(archive)==pin['sha256']
    run('setup',stage+'-install',[sys.executable,'-I','-B',root/'.github/scripts/install-tools.py','--archive',archive],root,environment('setup'))
    assert (root/'tools/.release-sha256').read_text().strip()==pin['sha256']
    assert all(digest(root/path)==want for path,want in sources.items())

def exercise(stage,root):
    env=environment(stage);work=Path(env['WORK']);work.mkdir(exist_ok=True,parents=True)
    result={};selected=(root/profile).exists()
    if selected:
        run(stage,'install-native',['mise','-C',str((root/profile).parent),'install','http:trureturing-proof-edges'],root,env)
        binary=Path(run(stage,'which',['mise','-C',str((root/profile).parent),'which','--tool','http:trureturing-proof-edges','trureturing-proof-edges'],root,env).read_text().strip())
        binaries[stage]=digest(binary);assert binaries[stage] in spec['release']['files'].values()
    cold=scratch/'cold worktree';cold.mkdir(exist_ok=True)
    if (root/direct).is_file():
        refused=run(stage,'cold',['bash',root/direct,cold,'D5.Probe',work/'cold.json'],root,env,3)
        assert refused.read_text().strip()=='EDGES_FAIL cold tree (no .lake/build)' and not (work/'cold.json').exists()
    for number,subject in subjects.items():
        module=subject['module'];math=host.parent/('math'+number);proof=out/stage/(number+'.json');expected=subject['accepted']
        if (root/direct).is_file():
            argv=['bash',root/direct,math,module,proof]
            if number=='19348':argv=['bash',root/'tools/scripts/agent/lean-exclusive.sh',*argv]
            log=run(stage,number+'-direct',argv,math,env)
            assert log.read_text().strip()==expected['extraction']
        else:
            log=run(stage,number+'-direct',['make','--no-print-directory','-s','-C',root,'deposit-proof-edges','WORKTREE='+str(math),'MODULE='+module,'OUT_JSON='+str(proof)],root,env)
            assert log.read_text().strip()==expected['extraction']
        assert digest(proof)==expected['edges'];reading=dict(proof=digest(proof),counts=expected['extraction'])
        if (root/shapes).is_file():
            table=run(stage,number+'-table',['bash',root/shapes,math,module],math,env)
            assert digest(table)==expected['table'],(number,digest(table),expected['table'])
            assert expected['extraction'] in (out/stage/(number+'-table.stderr')).read_text()
            reading['table']=digest(table)
        result[number]=reading
    logs=list(work.glob('proof-edges-*/proof-edges.log'));assert bool(logs)==selected
    return result

with TemporaryDirectory(prefix='deposit proof research ') as temp:
    scratch=Path(temp)
    for folder,sha in [(host,spec['head']),(previous,spec['base'])]:
        assert subprocess.check_output(['git','-C',folder,'rev-parse','HEAD'],text=True).strip()==sha
    install('original',previous,spec['previous'],spec['old_asset'],spec['old_sources'])
    install('ordinary',host,spec['selected'],spec['new_asset'],spec['new_sources'])
    assert not (previous/profile).exists() and digest(host/profile)==spec['profile']
    prepared=None
    for number,subject in subjects.items():
        math=host.parent/('math'+number);module=subject['module'];env=os.environ|{'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(host.parent)}
        assert subprocess.check_output(['git','-C',math,'rev-parse','HEAD'],text=True).strip()==subject['head']
        for path,wanted in subject['files'].items():assert digest(math/path)==wanted
        run('setup',number+'-upstream',['git','update-ref','refs/remotes/origin/dev',subject['base']],math,env)
        assert run('setup',number+'-merge-base',['git','merge-base','origin/dev','HEAD'],math,env).read_text().strip()==subject['base']
        if prepared is not None:
            assert (math/'lake-manifest.json').read_bytes()==(prepared/'lake-manifest.json').read_bytes()
            (math/'.lake').mkdir(exist_ok=True);(math/'.lake/packages').symlink_to(prepared/'.lake/packages',target_is_directory=True)
        run('setup',number+'-mathlib',['lake','exe','cache','get',*subject['imports']],math,env)
        run('setup',number+'-compile',['lake','build',module],math,env)
        prepared=math
    states['original']=exercise('original',previous)
    states['ordinary']=exercise('ordinary',host)
    saved=(host/profile).read_bytes();(host/profile).unlink()
    states['withdrawn']=exercise('withdrawn',host)
    (host/profile).write_bytes(saved);states['restored']=exercise('restored',host)
    (host/direct).rename(scratch/'old-proof-edges.sh')
    states['without_old_script']=exercise('without_old_script',host)
    (host/aggregate).unlink();(host/'tools').rename(scratch/'retired-tools')
    states['independent']=exercise('independent',host)
    assert not (host/'tools').exists() and not (host/aggregate).exists()
    assert all(states[s]==states['original'] for s in ['ordinary','withdrawn','restored','without_old_script'])
    for n,row in states['independent'].items():assert row=={k:v for k,v in states['original'][n].items() if k!='table'}
    assert len(set(binaries.values()))==1
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],binaries=binaries,states=states),indent=2)+'\n')
