from pathlib import Path
from hashlib import sha256
import json,os,subprocess
out=Path(os.environ['RUNNER_TEMP'])/'consumer-results';out.mkdir(exist_ok=True)
inputs=Path(os.environ['RUNNER_TEMP'])/'incoming'
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()=='30a03b58f296201c2a993e28cf24c32f0cbd9c45'
assert not subprocess.check_output(['git','status','--porcelain']) and not Path('Meta/tools-release.json').exists()
labels=['D5.S0.Conventions.TotalCode', 'Reg.Support.LegacyRelations.System']
expected={'with-seed': {'scoped-lean-report.json.input.attestation': '58c69f434e5045f3ddc0f77c08b783094341b43ac58567d907daa9299fe18bc6', 'scoped-lean-report.json': 'cbbba4ef4eaaa65eefd316441cbbfb58a83bd9266a570bc702a7280558f3eaa6', 'scoped-lean-report.json.materials.zip': '3fd8b3178c3ef57d76ac38b508bf5322491a944c65b5d351ee817a0862b1c8ed', 'scoped-lean-report.json.sha256': 'a014e61e18029aba61c0c36707398b7e7074efb58109d0856f0c91b5d1c2f80e', 'scoped-lean-report.json.provenance.json': '0690b837cddc135fba1674b90e43cca6b3fae29c45c1f3646ae2c844cb84f8d7'}, 'without-seed': {'scoped-lean-report.json.input.attestation': '58c69f434e5045f3ddc0f77c08b783094341b43ac58567d907daa9299fe18bc6', 'scoped-lean-report.json': 'cbbba4ef4eaaa65eefd316441cbbfb58a83bd9266a570bc702a7280558f3eaa6', 'scoped-lean-report.json.materials.zip': '3fd8b3178c3ef57d76ac38b508bf5322491a944c65b5d351ee817a0862b1c8ed', 'scoped-lean-report.json.sha256': 'a014e61e18029aba61c0c36707398b7e7074efb58109d0856f0c91b5d1c2f80e', 'scoped-lean-report.json.provenance.json': '7c8fff9bf2b6cb839bc96f7e9751212f3942519700a962f5481eebcff9656381'}}
plan=json.loads((inputs/'current-lean-plan.json').read_bytes())
assert set(labels)<=set(plan['targets']) and not plan['paths'] and not plan['definitions']
def nul(path,values):
    path.write_bytes(b''.join(os.fsencode(v)+bytes([0]) for v in values))
roots=out/'roots';nul(roots,[name.replace('.','/')+'.lean' for name in labels])
docs=out/'documents';nul(docs,[])
changed=inputs/'changed'
assert 'Meta/tools-release.json' in changed.read_bytes().decode().split(chr(0))
env=os.environ|dict(DOTNET_GCConserveMemory='9')
data=dict(source='30a03b58f296201c2a993e28cf24c32f0cbd9c45',reports={})
for label in ('with-seed','without-seed'):
    directory=inputs/('report-'+label)
    for name,digest in expected[label].items():
        assert sha256((directory/name).read_bytes()).hexdigest()==digest
    report=directory/'scoped-lean-report.json'
    listing=out/'reports';nul(listing,[report])
    common=['--changed-paths-from',str(changed),'--scoped-reports-from',str(listing)]
    checks=[
      ('scribe',[env['TRURETURING_SCRIBE_CONTENT'],'content-check','--scoped','--report',str(report),'--targets-from',str(roots),'--paths-from',str(docs)]),
      ('current',[env['TRURETURING_ADMISSION'],'check-current',*common,'--scope-base','0a1cee80c68b1d236ebc006f7948a1a93e6bd8a1']),
      ('delta',[env['TRURETURING_DELTA_ADMISSION'],'check-delta','--protected-base','0a1cee80c68b1d236ebc006f7948a1a93e6bd8a1',*common])]
    rows={};data['reports'][label]=rows
    for name,argv in checks:
        p=subprocess.run(argv,env=env,capture_output=True)
        (out/(label+'-'+name+'.stdout')).write_bytes(p.stdout)
        (out/(label+'-'+name+'.stderr')).write_bytes(p.stderr)
        lines=p.stdout.decode(errors='replace').splitlines()
        rows[name]=dict(exit=p.returncode,stdout=sha256(p.stdout).hexdigest(),stderr=sha256(p.stderr).hexdigest(),
                        tail=lines[-5:],errors=p.stderr.decode(errors='replace').splitlines()[-5:])
        (out/'results.json').write_text(json.dumps(data,indent=2))
