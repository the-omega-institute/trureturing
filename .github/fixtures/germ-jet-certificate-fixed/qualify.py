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
def execute(args,cwd):return subprocess.run(args,env=env,cwd=cwd,capture_output=True,timeout=3600)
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
    lock = host / 'Meta/tools-release.json'
    was_retired = spec.get('retired_host', False)
    assert lock.is_file() != was_retired
    lock_bytes = None if was_retired else lock.read_bytes()
    releases = host / 'build/tools-releases'
    marker = host / 'tools/.release-sha256'
    scoped_report = host / '.lake/build/stratalint/scoped-lean-report.json'
    def assert_no_aggregate():
        assert not marker.exists() and not list(releases.glob('*.tar.gz'))
    def render(stage):
        doc.unlink()
        for suffix in ('', '.sha256', '.input.attestation', '.provenance.json', '.materials.zip'):
            Path(str(scoped_report) + suffix).unlink(missing_ok=True)
        folder = out/'scribe'
        folder.mkdir(exist_ok=True)
        stdout, stderr = (folder/(stage+'.'+stream) for stream in ('stdout','stderr'))
        with stdout.open('wb') as log, stderr.open('wb') as errors:
            result = subprocess.run(['make','emit'],cwd=host,env=env,stdout=log,stderr=errors,timeout=5100)
        receipt = dict(exit=result.returncode,stdout=sha(stdout.read_bytes()),stderr=sha(stderr.read_bytes()))
        assert result.returncode == 0, stderr.read_bytes()[-2000:]
        assert doc.read_bytes() == original_doc
        receipt['report_bytes'] = scoped_report.stat().st_size
        assert receipt['report_bytes'] > 0
        return receipt
    # The current Makefile selects the released report workspace when the legacy lock is absent.
    assert_no_aggregate()
    if not was_retired:
        lock.unlink()
    try:
        rendering = render('emit-without-aggregate')
        assert_no_aggregate()
    finally:
        if not was_retired:
            lock.write_bytes(lock_bytes)
    cmd,=re.findall(r'`(mise -C Meta/germ-jet-certificate [^`]+)`',doc.read_text())
    assert cmd==spec['command']
    args=shlex.split(cmd)
    assert args[args.index('-C',4)+1]=='../..'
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
    assert_no_aggregate()
    assert not git(host,'status','--porcelain') and not git(history,'status','--porcelain')
    normal_rendering = normal_setup = pinned_digest = None
    # The released report workspace may project input sources during the first render.
    for path in (host / 'tools', releases):
        if path.exists():
            path.rename(scratch / ('retired-' + path.name))
    if not was_retired:
        # Re-run the unchanged ordinary recipe with the aggregate version declared by this checkout.
        normal_install = execute([sys.executable, '-I', '-B', host/'.github/scripts/install-tools.py'], host)
        normal_setup = write('scribe', 'ordinary-tools-install', normal_install)
        assert normal_install.returncode == 0, normal_install.stderr[-2000:]
        pinned_digest = json.loads(lock_bytes)['sha256']
        assert marker.read_text().strip() == pinned_digest
        assert sha((releases / (pinned_digest + '.tar.gz')).read_bytes()) == pinned_digest
        # The ordinary reporter loads its managed producer from the installed Tools tree.
        # A clean aggregate installation contains its sources, so build that declared project.
        producer = host/'tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll'
        project = host/'tools/StrataLint.Lean/StrataLint.Lean.csproj'
        assert project.is_file()
        build = execute(['dotnet','build',str(project),'-c','Release','--nologo'],host)
        managed = write('scribe','prepare-ordinary-managed-producer',build)
        assert managed['exit']==0 and producer.is_file(),build.stderr[-2000:]
        target = stem.replace('/','.')
        prepare = execute(['make','lean-report-prepare','LEAN_TARGETS='+target],host)
        prepared = write('scribe','prepare-ordinary-certificate-report',prepare)
        assert prepared['exit']==0,prepare.stderr[-2000:]
        normal_setup['producer_sha256']=sha(producer.read_bytes())
        normal_setup['prepare']=prepared
        normal_rendering = render('emit-with-ordinary-pin')
        assert not git(host,'status','--porcelain')
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,binaries=binaries,pin=spec['pin'],
             installer=installation,rendering=rendering,normal_rendering=normal_rendering,normal_setup=normal_setup,normal_pin=pinned_digest,mirror=sha(original_doc)),indent=2)+'\n')
