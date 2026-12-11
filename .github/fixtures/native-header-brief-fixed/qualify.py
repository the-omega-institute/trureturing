"""Run research brief commands on the original module and compare their exact diagnostics."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,shlex,shutil,subprocess,sys,tarfile,tomllib

host,previous,fx,out=[Path(v).resolve() for v in sys.argv[1:]]
out.mkdir(exist_ok=True,parents=True)
spec=json.loads((fx/'binding.json').read_bytes())
module=spec['subject']['module']
profile=Path('Meta/research-header-check/mise.toml')
aggregate=Path('Meta/tools-release.json')
pkg='trureturing-admission'
archives={}
def digest(file):
    with file.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run(cmd,cwd,env=None):
    return subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,timeout=900)
def install(folder,pin,asset,hashes):
    f=scratch/(folder.name+'.tar.gz')
    with f.open('wb') as dest:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(asset)],stdout=dest,check=True)
    assert digest(f)==pin['sha256'] and json.loads((folder/aggregate).read_bytes())==pin
    result=run([sys.executable,'-I','-B',folder/'.github/scripts/install-tools.py','--archive',f],folder)
    assert result.returncode==0,result.stderr
    assert all(digest(folder/p)==h for p,h in hashes.items())
def render(folder,stage):
    dest=out/stage/'briefs'
    result=run([sys.executable,'-B',fx/'render.py',folder,scratch/stage,dest,module],folder)
    assert result.returncode==0,result.stderr
    return {p.stem:p.read_text() for p in dest.glob('*.md')}
def commands(briefs,selected,modern):
    assert set(briefs)=={'implementation','continuation','rework','mirror','review','guide'}
    result={}
    for name,body in briefs.items():
        prefix=spec['new'] if selected else spec['old']
        if modern:
            assert ('`'+str(profile)+'`') in body
            found=re.findall(r'`('+re.escape(prefix)+r' [^`\n]+)`',body)
            assert len(found)==1,(name,found)
            argv=shlex.split(found[0])
            mod=argv[-1]
            assert mod in (module+'.lean','<module>.lean'),(name,mod)
            argv[-1]=module+'.lean'
            result[name]=argv
        else:
            assert spec['new'] not in body and 'header-check.sh' in body
            result[name]=shlex.split(spec['old'])+[module+'.lean']
    return result
def compile_cases(stage,folder,briefs,selected,modern,env):
    cmds=commands(briefs,selected,modern)
    sample=folder/(module+'.lean');original=sample.read_bytes()
    assert digest(sample)==spec['subject']['source']
    malformed=original.replace(b'   utility: none',b'   utility:none',1)
    incident=original.replace(b'   utility: none\n',b'',1).replace(b'   generality: I\n',b'   generality: I\n   utility: none\n',1)
    assert len({original,malformed,incident})==3
    output={}
    try:
        for label,data,expected in [('accepted',original,0),('malformed',malformed,1),('order-incident',incident,1)]:
            sample.write_bytes(data)
            for name,args in cmds.items():
                argv=list(args)
                if selected:
                    assert argv.pop(0)=='MISE_ACTIVATE_AGGRESSIVE=1'
                    argv=[str(folder) if a=='$PWD' else a for a in argv]
                result=run(argv,folder,env)
                assert result.returncode==expected,(stage,label,name,result.stdout,result.stderr)
                key=name+'-'+label
                for extension,data in [('stdout',result.stdout),('stderr',result.stderr)]:
                    (out/stage/(key+'.'+extension)).write_bytes(data)
                output[key]=[result.returncode,hashlib.sha256(result.stdout).hexdigest(),hashlib.sha256(result.stderr).hexdigest()]
    finally:sample.write_bytes(original)
    return output

with TemporaryDirectory(prefix='research header host ') as tmp:
    scratch=Path(tmp).resolve()
    for folder,sha in ((host,spec['head']),(previous,spec['base'])):
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=folder,text=True).strip()==sha
    env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':os.pathsep.join(map(str,(host,previous))),
                    'MISE_CEILING_PATHS':str(host.parent),'MISE_ACTIVATE_AGGRESSIVE':'1','PYTHONDONTWRITEBYTECODE':'1'}|{
                    'MISE_'+k+'_DIR':str(scratch/k) for k in ('DATA','STATE','CONFIG','CACHE')}
    install(previous,spec['previous'],spec['old_asset'],spec['old_sources'])
    install(host,spec['selected'],spec['new_asset'],spec['new_sources'])
    assert digest(host/profile)==spec['profile']
    a=render(previous,'original');b=render(host,'ordinary')
    binary=Path(subprocess.check_output(['mise','--quiet','-C',profile.parent,'exec','http:'+pkg,'--','which',pkg],cwd=host,env=env,text=True).strip()).resolve()
    assert binary.is_file()
    metadata=tomllib.loads((host/profile).read_text())['tools']['http:'+pkg]
    platform='macos-arm64' if sys.platform=='darwin' else 'linux-arm64'
    asset=metadata['platforms'][platform]
    archive=scratch/'native.tar.gz'
    subprocess.run(['curl','--fail','--silent','--show-error','--location',asset['url'],'--output',archive],check=True)
    assert 'sha256:'+digest(archive)==asset['checksum']
    with tarfile.open(archive) as tar:
        entry,=[m for m in tar.getmembers() if m.name.removeprefix('./')==pkg]
        binaryhash=hashlib.sha256(tar.extractfile(entry).read()).hexdigest()
    assert digest(binary)==binaryhash
    states={'original':compile_cases('original',previous,a,False,False,env),
            'ordinary':compile_cases('ordinary',host,b,True,True,env)}
    pin=(host/profile).read_bytes();(host/profile).unlink()
    states['withdrawn']=compile_cases('withdrawn',host,render(host,'withdrawn'),False,True,env)
    (host/profile).write_bytes(pin)
    states['restored']=compile_cases('restored',host,render(host,'restored'),True,True,env)
    for p in (host/aggregate,host/'tools',host/'build/tools-releases'):
        if p.exists():p.rename(scratch/('retired-'+p.name))
    # Withdraw the historical shell test fixture carried by the issued project-test package, too.
    bundled=binary.parent/'header-check/tools/scripts/agent/header-check.sh'
    assert bundled.is_file()
    bundled.rename(scratch/'legacy-header-check.sh')
    (out/'independent').mkdir()
    states['independent']=compile_cases('independent',host,b,True,True,env)
    assert all(row==states['original'] for row in states.values())
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],subject=spec['subject']['source'],states=states,
          selected_asset=asset['checksum'],native_binary=binaryhash),indent=2)+'\n')
