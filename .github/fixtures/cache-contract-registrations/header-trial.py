"""Exercise the released native header checker, old provider and original research shell on one checkout."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,shlex,shutil,subprocess,sys,tomllib
fx=Path(__file__).resolve().parent
spec=json.loads((fx/'registration.json').read_bytes())
ref=spec['header'];host=Path.cwd().resolve()
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations/header'
out.mkdir()
profile=host/'Meta/research-header-check/mise.toml'
assert profile.read_text()==ref['version']
raw=profile.read_bytes()
oldpin=(fx/'historical-header.toml').read_bytes()
source=host/ref['module'];original=source.read_bytes()
assert hashlib.sha256(original).hexdigest()==ref['source']
assert subprocess.check_output(['git','rev-parse','HEAD^{tree}'],text=True).strip()==spec['selected_tree']
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
with TemporaryDirectory(prefix='research-header-oracle ') as tmp:
    tmp=Path(tmp)
    reference=tmp/'reference'
    for name,digest in ref['inputs'].items():
        path=reference/name;path.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(fx/'oracle'/name,path)
        assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
    subprocess.run(['git','init','-q',reference],check=True)
    historical=['/bin/bash',reference/spec['removed'][0]]
    native=shlex.split(ref['command']);assert native.pop(0)=='MISE_ACTIVATE_AGGRESSIVE=1'
    native=[str(host) if v=='$PWD' else v for v in native]
    env=os.environ|dict(MISE_ACTIVATE_AGGRESSIVE='1',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_YES='1')
    env.update({'MISE_'+k+'_DIR':str(tmp/k) for k in ('DATA','STATE','CONFIG','CACHE')})
    def binary():
        result=subprocess.check_output(['mise','--quiet','-C',profile.parent,'exec','http:trureturing-admission','--','which','trureturing-admission'],env=env,text=True).strip()
        return Path(result).resolve()
    candidate=binary()
    fixture=candidate.parent/'header-check'/spec['removed'][0]
    assert fixture.is_file()
    fixture.rename(tmp/'retained-fixture.sh')
    cases=[('valid',original,0),('bad-utility',original.replace(b'   utility: none',b'   utility:none',1),1),
           ('incident',original.replace(b'   utility: none\n',b'',1).replace(b'   generality: I\n',b'   generality: I\n   utility: none\n',1),1),
           ('six-line',original.replace(b'   utility: none\n',b'',1),0)]
    assert len({data for label,data,rc in cases})==len(cases)
    observed={};binaries={}
    try:
        for stage,content,argv in [('original',raw,historical),('selected',raw,native),('rollback',oldpin,native),('restored',raw,native)]:
            profile.write_bytes(content)
            if stage!='original':
                executable=binary();binaries[stage]=hashlib.sha256(executable.read_bytes()).hexdigest()
                if stage=='rollback':assert executable!=candidate and (executable.parent/'header-check'/spec['removed'][0]).is_file()
                else:assert executable==candidate and not fixture.exists()
            rows={}
            for label,value,code in cases:
                source.write_bytes(value)
                res=subprocess.run(argv+[ref['module']],env=env,cwd=host,capture_output=True)
                assert res.returncode==code,(stage,label,res.stdout,res.stderr)
                for tag,d in [('stdout',res.stdout),('stderr',res.stderr)]:(out/(stage+'-'+label+'.'+tag)).write_bytes(d)
                rows[label]=[code,hashlib.sha256(res.stdout).hexdigest(),hashlib.sha256(res.stderr).hexdigest()]
            observed[stage]=rows
    finally:
        profile.write_bytes(raw);source.write_bytes(original)
    assert all(r==observed['original'] for r in observed.values())
    assert binaries['rollback']!=binaries['selected']==binaries['restored']
    (out/'result.json').write_text(json.dumps(dict(tree=spec['selected_tree'],historical=ref['historical'],subject=ref['source'],states=observed,binaries=binaries),indent=2)+'\n')
