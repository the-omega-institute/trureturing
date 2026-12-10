"""Replay the installed implementation brief against the original A077864 Git graph."""
from pathlib import Path
from hashlib import sha256
import os,json,subprocess,platform,shlex,tempfile,shutil

binding=json.loads((fixture/'inflight-inputs.json').read_bytes())
system='macos-26' if platform.system()=='Darwin' else 'ubuntu-24.04-arm'
brief=(fixture/('inflight-brief-'+system+'.md')).read_text()
command=binding['new'];subject=binding['subject']
assert '`'+command+' "$PWD"`' in brief and '`Meta/inflight-modules/mise.toml` exists' in brief
stage=out/'inflight';stage.mkdir()
with tempfile.TemporaryDirectory(prefix='inflight census ') as tmp:
    scratch=Path(tmp)
    graph=scratch/'graph.git';graph.mkdir()
    def git(repo,*args):return subprocess.check_output(['git','-C',repo,*args],text=True).strip()
    git(graph,'init','--bare','-q')
    hist=Path(os.environ['GITHUB_WORKSPACE'])/'dispatch-graph'
    (graph/'objects/info/alternates').write_text(git(hist,'rev-parse','--path-format=absolute','--git-path','objects')+'\n')
    shallow=Path(git(hist,'rev-parse','--path-format=absolute','--git-path','shallow'))
    if shallow.is_file():shutil.copyfile(shallow,graph/'shallow')
    assert git(graph,'rev-parse',subject['head']+'^')==subject['base']
    git(graph,'update-ref','refs/remotes/origin/dev',subject['base'])
    branch='refs/remotes/origin/'+subject['branch']
    args=[str(host) if token=='$PWD' else token for token in shlex.split(command)]
    settings=env|{'MISE_'+key+'_DIR':str(scratch/key) for key in ('DATA','CACHE','CONFIG','STATE')}
    for label,expected in [('absent',b''),('active',b'TrinomialOddDiagonalRationalSeries\n'),('removed',b'')]:
        if label=='active':git(graph,'update-ref',branch,subject['head'],'0'*40)
        if label=='removed':git(graph,'update-ref','-d',branch,subject['head'])
        with (stage/(label+'.stderr')).open('wb') as err:
            data=subprocess.check_output([*args,graph],cwd=host,env=settings,stderr=err)
            assert data==(fixture/('inflight-'+label+'-'+system+'.stdout')).read_bytes()==expected
            (stage/(label+'.stdout')).write_bytes(data)
            assert subprocess.check_output([*args,graph,'module-list'],cwd=host,env=settings,stderr=err)==b''
            assert (graph/'module-list').read_bytes()==expected
    path=Path(subprocess.check_output(['mise','-C',host/'Meta/inflight-modules','which','--tool','http:trureturing-inflight-modules','trureturing-inflight-modules'],cwd=host,env=settings,text=True).strip())
    signature=sha256(path.read_bytes()).hexdigest()
    assert signature==binding['release']['binaries']['trureturing-inflight-modules-'+('macos-aarch64' if system=='macos-26' else 'linux-aarch64')]
    (stage/'receipt.json').write_text(json.dumps(dict(binary=signature,brief=sha256(brief.encode()).hexdigest(),source=subject['head']),indent=2)+'\n')
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
