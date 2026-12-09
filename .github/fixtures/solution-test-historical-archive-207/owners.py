"""Use the installed historical TestEvidence binary to measure selection with and without the host registry."""
from pathlib import Path
import hashlib,json,subprocess
host=Path.cwd()
out=Path(__import__('os').environ['RUNNER_TEMP'])/'solution-history'
out.mkdir(exist_ok=True)
project=Path('tools/StrataLint.TestEvidence/StrataLint.TestEvidence.csproj')
with (out/'owner-build.log').open('wb') as log:
    subprocess.run(['dotnet','build',project,'-c','Release','-p:RestoreLockedMode=true','-nr:false','--verbosity','quiet'],check=True,stdout=log,stderr=subprocess.STDOUT)
dll,=(project.parent/'bin/Release').glob('net*/StrataLint.TestEvidence.dll')
registry=host/'Meta/engineering-projects.json'
raw=registry.read_bytes()
command=['dotnet',str(dll),'list-test-owner-assemblies','--repository',str(host),'--target',str(host/'tools/StrataLint.sln'),'--filtered','false']
try:
    registry.unlink()
    absent=subprocess.run(command,capture_output=True)
finally:
    registry.write_bytes(raw)
present=subprocess.run(command,capture_output=True)
for label,proc in [('missing',absent),('present',present)]:
    (out/('owners-'+label+'.stdout')).write_bytes(proc.stdout)
    (out/('owners-'+label+'.stderr')).write_bytes(proc.stderr)
assert absent.returncode and b'Meta/engineering-projects.json' in absent.stderr
assert present.returncode==0
owners=present.stdout.decode().splitlines()
assert len(owners)==len(set(owners))>1
h=lambda x:hashlib.sha256(x).hexdigest()
facts={'host':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),'source':json.loads((host/'Meta/tools-release.json').read_bytes())['source_sha'],'binary_sha256':h(dll.read_bytes()),'host_registry_sha256':h(raw),'owners':owners,'without_registry':absent.returncode,'with_original':present.returncode}
(out/'owners.json').write_text(json.dumps(facts,indent=2)+'\n')
