import os,shlex,sys
from hashlib import sha256
generality=json.loads((fixture/'generality-binding.json').read_bytes())
with TemporaryDirectory(prefix='generality retirement ') as tmp:
    scratch=Path(tmp)
    command=generality['command']
    assert chr(96)+command+' REPO LEAN_FILE'+chr(96) in (host/generality['guide']).read_text()
    settings=env|{'MISE_'+part+'_DIR':str(scratch/part) for part in ('DATA','CACHE','CONFIG','STATE')}
    settings.update(MISE_YES='1',MISE_QUIET='1')
    def read_command(name,argv):
        result=subprocess.run(argv,cwd=host,env=settings,capture_output=True)
        (out/('generality-'+name+'.stdout')).write_bytes(result.stdout)
        (out/('generality-'+name+'.stderr')).write_bytes(result.stderr)
        assert result.returncode==0,(name,result.returncode,result.stderr[-1800:])
        return result.stdout
    wrapper=scratch/'guide'
    wrapper.write_text('#!/bin/sh\ncd '+shlex.quote(str(host))+'\nexec '+command+' "$@"\n')
    wrapper.chmod(0o755)
    probe=fixture/'generality-probe'
    incident=Path(os.environ['GITHUB_WORKSPACE'])/'reported'
    fixed=incident.parent/'corrected'
    report=read_command('comparison',[sys.executable,'-B',probe/'compare.py',wrapper,probe/'historical.sh',incident,fixed]).decode()
    assert 'PASS archived 14-edge report' in report
    readings={}
    for key,repository,module in [('reported',incident,'D5/S3/ContinuousObservables/FreePermutationObserverDistance.lean'),
        ('clean',fixed,'D5/S0/Rewriting/GuardedBoxPaths.lean'),('instance',fixed,'D5/S1/Digit/Raw.lean')]:
        assert (repository/module).is_file()
        output=read_command(key,[wrapper,repository,module])
        readings[key]=[0,output.decode(),(out/('generality-'+key+'.stderr')).read_text()]
    query=['mise','-C',str(host/'Meta/generality'),'which','--tool','http:trureturing-generality','trureturing-generality']
    executable=Path(read_command('which',query).decode().strip())
    binary=sha256(executable.read_bytes()).hexdigest()
    assert binary in generality['release']['binaries'].values()
    (out/'generality-reading.json').write_text(json.dumps(dict(binary=binary,readings=readings),indent=2))
    assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
