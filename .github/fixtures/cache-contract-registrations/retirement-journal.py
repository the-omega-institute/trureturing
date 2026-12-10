import os,shlex,sys
from hashlib import sha256
journal=json.loads((fixture/'journal-binding.json').read_bytes())
with TemporaryDirectory(prefix='journal retirement ') as tmp:
    scratch=Path(tmp)
    command=journal['command']
    assert chr(96)+command+' JOURNAL VOLUME OUTPUT'+chr(96) in (host/journal['guide']).read_text()
    settings=env|{'MISE_'+part+'_DIR':str(scratch/part) for part in ('DATA','CACHE','CONFIG','STATE')}
    settings.update(MISE_YES='1',MISE_QUIET='1')
    def read_command(name,argv):
        result=subprocess.run(argv,cwd=host,env=settings,capture_output=True)
        (out/('journal-'+name+'.stdout')).write_bytes(result.stdout)
        (out/('journal-'+name+'.stderr')).write_bytes(result.stderr)
        assert result.returncode==0,(name,result.returncode,result.stderr[-1800:])
        return result.stdout
    wrapper=scratch/'guide'
    wrapper.write_text('#!/bin/sh\ncd '+shlex.quote(str(host))+'\nexec '+command+' "$@"\n')
    wrapper.chmod(0o755)
    probe=fixture/'journal-probe'
    report=read_command('comparison',[sys.executable,'-B',probe/'compare.py',wrapper,probe/'historical.sh']).decode()
    assert 'PASS six publisher indexes, seven extracted papers' in report
    assert len(json.loads(report.splitlines()[0]))==6
    query=['mise','-C',str(host/'Meta/journal-fetch'),'which','--tool','http:trureturing-journal-fetch','trureturing-journal-fetch']
    executable=Path(read_command('which',query).decode().strip())
    binary=sha256(executable.read_bytes()).hexdigest()
    assert binary in journal['release']['binaries'].values()
    (out/'journal-reading.json').write_text(json.dumps(dict(binary=binary,volumes=json.loads(report.splitlines()[0])),indent=2))
    assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
