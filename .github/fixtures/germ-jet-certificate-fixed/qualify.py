from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,re,shlex,subprocess,sys

host,history,fixtures,out=[Path(x).resolve() for x in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
spec=json.loads((fixtures/'binding.json').read_bytes())
env=os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_YES':'1','MISE_QUIET':'1','DOTNET_NOLOGO':'1','DOTNET_CLI_UI_LANGUAGE':'en-US','VSLANG':'1033'}
program='trureturing-germ-jet-certificate'
def sha(data):return sha256(data).hexdigest()
def execute(args,cwd):return subprocess.run(args,env=env,cwd=cwd,capture_output=True,timeout=900)
def git(folder,*args):return subprocess.check_output(['git','-C',folder,*args],text=True).strip()
def write(stage,case,run):
    folder=out/stage;folder.mkdir(exist_ok=True)
    for stream in ('stdout','stderr'):(folder/(case+'.'+stream)).write_bytes(getattr(run,stream))
    return dict(exit=run.returncode,stdout=sha(run.stdout),stderr=sha(run.stderr))
assert git(host,'rev-parse','HEAD')==spec['head'] and git(history,'rev-parse','HEAD')==spec['historical']
assert not (host/'tools').exists() and not (history/'tools').exists() and not git(history,'status','--porcelain')
stem='D5/S3/Analytic/GermWindow/GermZeroCertificate'
module=host/(stem+'.lean')
doc=host/('Blueprint/'+stem+'.md')
source=Path('Blueprint/'+stem+'.scribe.cs')
assert sha(module.read_bytes())==spec['module'] and sha((history/(stem+'.lean')).read_bytes())==spec['module']
with TemporaryDirectory(prefix='germ jet ') as tmp:
    scratch=Path(tmp)
    for key in ('DATA','CACHE','STATE'):env['MISE_'+key+'_DIR']=str(scratch/key.lower())
    env['MISE_TRUSTED_CONFIG_PATHS']=os.pathsep.join(map(str,[host,history]))
    env['MISE_CEILING_PATHS']=str(host.parent)
    archive=scratch/'tools.tar.gz'
    with archive.open('wb') as dst:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
                        'repos/the-omega-institute/trureturing-tools/releases/assets/'+str(spec['asset'])],stdout=dst,check=True)
    assert json.loads((history/'Meta/tools-release.json').read_bytes())==spec['pin']
    assert sha(archive.read_bytes())==spec['pin']['sha256']
    old=execute([sys.executable,'-I','-B',history/'.github/scripts/install-tools.py','--archive',archive],history)
    installation=write('original','installer',old)
    assert old.returncode==0,old.stderr
    assert (history/'tools/.release-sha256').read_text().strip()==spec['pin']['sha256']
    script=history/'tools/scripts/agent/germ_jet_certificate.py';assert sha(script.read_bytes())==spec['script']
    # Rebuild the Blueprint text from its real managed source using the host's own published Scribe.
    original_doc=doc.read_bytes()
    scope=scratch/'scope.paths';scope.write_bytes(str(source).encode()+b'\0')
    env.update(PATHS=str(scope),BASE=spec['base'])
    doc.unlink()
    rendered=execute(['make','emit'],host)
    rendering=write('scribe','emit',rendered)
    assert rendered.returncode==0,rendered.stderr[-1800:]
    assert doc.read_bytes()==original_doc
    cmd,=re.findall(r'`(mise -C Meta/germ-jet-certificate [^`]+)`',doc.read_text())
    assert cmd==spec['command']
    args=shlex.split(cmd)
    assert args[args.index('-C',4)+1]=='$PWD'
    args[args.index('$PWD')]=str(host)
    cut=args.index('--modes')
    new_prefix=args[:cut]
    opts=args[cut:]
    profile=host/'Meta/germ-jet-certificate/mise.toml';active=profile.read_bytes()
    assert sha(active)==spec['profile']
    def install(release):
        cli=['mise','-C',str(profile.parent)]
        selected=execute(cli+['install','http:'+program],host)
        assert selected.returncode==0,selected.stderr
        found=execute(cli+['which','--tool','http:'+program,program],host)
        assert found.returncode==0
        digest=sha(Path(found.stdout.decode().strip()).read_bytes())
        assert digest in release['binaries'].values()
        return digest
    def run_cases(stage, prefix, rollback=False):
        scope=scratch/stage
        scope.mkdir()
        generated=scope/'generated.lean';meta=scope/'data.json';keep=scope/'existing.json';keep.write_bytes(b'kept')
        modified=scope/'changed.lean';modified.write_bytes(module.read_bytes()+b'-- changed\n')
        missing=scope/'absent.lean'
        rows={}
        values=[('generate',['--modes','0-60','--output',generated,'--metadata',meta],0),
                ('documented',[str(keep) if x=='METADATA_JSON' else x for x in opts],0),
                ('generated',['--modes','0-60','--output',generated,'--metadata',keep,'--check'],0),
                ('changed',['--modes','0-60','--output',modified,'--metadata',keep,'--check'],1),
                ('missing',['--modes','0-60','--output',missing,'--metadata',keep,'--check'],1),
                ('range',['--modes','0-59','--output',missing,'--metadata',keep,'--check'],2),
                ('prefix',['--mod','0-60','--out',module,'--met',keep,'--ch'],2 if rollback else 0)]
        for case,options,expected in values:
            run=execute([*prefix,*options],history if stage=='original' else host)
            rows[case]=write(stage,case,run)
            assert run.returncode==expected and not run.stdout,(stage,case,run.stderr)
            if expected==0:assert not run.stderr
            if expected==1:assert b'generated output differs:' in run.stderr
            if case=='range' and not rollback:assert b'--modes must be exactly 0-60' in run.stderr
        assert keep.read_bytes()==b'kept' and not missing.exists()
        assert sha(generated.read_bytes())==spec['module'] and sha(meta.read_bytes())==spec['metadata']
        (out/stage/'measurements.json').write_bytes(meta.read_bytes())
        (out/stage/'module.sha256').write_text(sha(generated.read_bytes())+'\n')
        return rows
    states={'original':run_cases('original',[sys.executable,'-B',script])}
    binaries={'selected':install(spec['release'])}
    states['selected']=run_cases('selected',new_prefix)
    profile.write_text(spec['rollback_profile'])
    assert git(host,'diff','--name-only')=='Meta/germ-jet-certificate/mise.toml'
    binaries['rollback']=install(spec['previous'])
    assert binaries['selected']!=binaries['rollback']
    states['rollback']=run_cases('rollback',new_prefix,True)
    profile.write_bytes(active)
    binaries['restored']=install(spec['release'])
    states['restored']=run_cases('restored',new_prefix)
    assert binaries['restored']==binaries['selected']
    assert not (host/'tools').exists() and not git(host,'status','--porcelain') and not git(history,'status','--porcelain')
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,binaries=binaries,pin=spec['pin'],
             installer=installation,rendering=rendering,mirror=sha(original_doc)),indent=2)+'\n')
