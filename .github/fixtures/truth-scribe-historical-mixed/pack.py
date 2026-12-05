from pathlib import Path
import hashlib
import json
import os
import subprocess
import zipfile

root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'truth-pack-observed'
out.mkdir()
kind=os.environ['TRUTH_PACK_ROLE']
refs=json.loads(os.environ['TRUTH_PACK_REFS'])
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save():
    tmp=out/'receipt.part'
    tmp.write_text(json.dumps(row,indent=2)+'\n')
    tmp.replace(out/'receipt.json')
def record(label, argv):
    log=out/(label+'.log')
    with log.open('wb') as output:
        result=subprocess.run(argv,stdout=output,stderr=subprocess.STDOUT)
    row['commands'][label]={'argv':list(map(str,argv)),'exit':result.returncode,'log':digest(log)}
    save()
    if result.returncode:
        print(log.read_bytes()[-3500:].decode(errors='replace'),flush=True)
        raise SystemExit(result.returncode)
    return log.read_text(errors='replace')
assert kind in ('released','historical')
assert git('rev-parse','HEAD')==refs[kind] and not git('status','--porcelain')
assert not any(Path(x).exists() for x in ['tools','.lake','build/tools-releases','Generated/scribe-release'])
row={'revision':refs[kind],'kind':kind,'platform':os.uname().sysname,'arch':os.uname().machine,'commands':{},'runs':{}}
save()
legacy=kind=='historical'
assert not legacy and Path('Meta/tools-release.json').is_file() and Path('.config/mise/conf.d/scribe.toml').is_file()
record('install',['make','install-tools'])
scope='Meta/tools-release.json' if legacy else '.config/mise/conf.d/scribe.toml'
objects=subprocess.check_output(['git','ls-tree','HEAD','--',scope,'Golden/Projection','global.json','Directory.Build.props','Directory.Build.targets','Directory.Packages.props','NuGet.Config','NuGet.config'])
version=subprocess.check_output(['dotnet','--version'])
fingerprint=subprocess.check_output(['git','hash-object','--stdin'],input=objects+version).decode().strip()
os.environ.update(TRUTH_RELEASE_SCRIBE_CACHE=str(out/'cache'),TRUTH_RELEASE_SCRIBE_INPUT=fingerprint,TRUTH_RELEASE_SCRIBE_RECEIPT=str(out/'cache-receipt'))
pack=out/'scribe-resources.zip' if legacy else root/'Generated/scribe-release/scribe-resources.zip'
project='tools/StrataLint.Scribe/StrataLint.Scribe.csproj'
args=['dotnet','run','--project',project,'--configuration','Release','--','resources','pack','--out',pack] if legacy else ['make','scribe-release']
for temperature in ('cold','warm'):
    if legacy:pack.unlink(missing_ok=True)
    (out/'cache-receipt').unlink(missing_ok=True)
    record(temperature,args)
    with zipfile.ZipFile(pack) as archive:
        count=len(archive.infolist())
        assert count==len(set(archive.namelist())) and count>1
        manifest=archive.read('manifest.json')
        (out/(temperature+'-manifest.json')).write_bytes(manifest)
        entries={entry.filename:{'bytes':entry.file_size,'sha256':hashlib.sha256(archive.read(entry)).hexdigest()} for entry in archive.infolist()}
    (out/(temperature+'-entries.json')).write_text(json.dumps(entries,sort_keys=True)+'\n')
    row['runs'][temperature]={'sha256':digest(pack),'bytes':pack.stat().st_size,'entries':count,'totalSha256':json.loads(manifest)['totalSha256'],'cache':(out/'cache-receipt').read_text()}
    save()
assert row['runs']['cold']['sha256']==row['runs']['warm']['sha256']
row['tools_after']=Path('tools').exists();row['archive_after']=[p.name for p in Path('build/tools-releases').glob('*.tar.gz')]
row['stamp']=Path('tools/.release-sha256').read_text().strip() if Path('tools/.release-sha256').exists() else None
assert not git('diff','--name-only','HEAD')
assert row['stamp'] and len(row['archive_after'])==1 and row['commands']['cold']['argv']==['make','scribe-release']
save()
