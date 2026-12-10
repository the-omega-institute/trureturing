import os,shlex,sys
from hashlib import sha256
surface=json.loads((fixture/"surface-binding.json").read_bytes())
with TemporaryDirectory(prefix='surface retirement ') as tmp:
    scratch=Path(tmp)
    command=surface['command']
    assert chr(96)+command+' TREE'+chr(96) in (host/surface['guide']).read_text()
    settings=env|{'MISE_'+part+'_DIR':str(scratch/part) for part in ('DATA','CACHE','CONFIG','STATE')}
    settings.update(MISE_YES='1',MISE_QUIET='1')
    def read_command(name,argv):
        result=subprocess.run(argv,cwd=host,env=settings,capture_output=True)
        (out/('surface-'+name+'.stdout')).write_bytes(result.stdout)
        (out/('surface-'+name+'.stderr')).write_bytes(result.stderr)
        assert result.returncode==0,(name,result.returncode,result.stderr[-1800:])
        return result.stdout
    wrapper=scratch/'guide'
    wrapper.write_text('#!/bin/sh\ncd '+shlex.quote(str(host))+'\nexec '+command+' "$@"\n')
    wrapper.chmod(0o755)
    probe=fixture/'surface-probe'
    dest=host/'Meta/current-admission'
    read_command('install',['mise','-C',dest,'install','http:trureturing-admission'])
    ad=Path(read_command('engine',['mise','-C',dest,'which','--tool','http:trureturing-admission','trureturing-admission']).decode().strip())
    engine=ad.resolve().parent/'managed/StrataLint.Engine.dll'
    queries=['mise','-C',host/'Meta/judge-surface','which','--tool','http:trureturing-judge-surface','trureturing-judge-surface']
    def scan(label,argv):
        result=subprocess.run(argv,cwd=host,env=settings,capture_output=True)
        (out/(label+'.stdout')).write_bytes(result.stdout);(out/(label+'.stderr')).write_bytes(result.stderr)
        assert result.returncode in (0,1) and result.stdout.splitlines()[-1].startswith(b'REAL_SURFACE_RESULT files=')
        return result.returncode,result.stdout,result.stderr
    original=probe/'operator.sh'
    assert not (host/'tools').exists()
    actual=scan('standalone',[wrapper,host,'--engine',engine])
    cli=host/'tools/StrataLint.Cli/bin/Release';cli.mkdir(parents=True);(cli/'net10.0').symlink_to(engine.parent,target_is_directory=True)
    import shutil
    try:
        reference=scan('old-on-same-inventory',['bash',original,host])
        assert actual==reference
    finally:
        shutil.rmtree(host/'tools')
    binary=sha256(Path(read_command('which',queries).decode().strip()).read_bytes()).hexdigest()
    assert binary in surface['release']['binaries'].values()
    (out/'surface-reading.json').write_text(json.dumps(dict(binary=binary,engine=sha256(engine.read_bytes()).hexdigest(),exit=actual[0],stdout=sha256(actual[1]).hexdigest(),summary=actual[1].decode().splitlines()[-1]),indent=2))
    assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
