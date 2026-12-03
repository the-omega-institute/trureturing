from pathlib import Path
import hashlib,json,os,subprocess,tarfile
d=Path(__file__).resolve().parent
w=d/'host'
def git(*a):return subprocess.check_output(['git',*a],cwd=w)
released=Path(os.environ['PROBE_RELEASED'])
dlls=released/'tools/StrataLint.Scribe/bin/Release/net10.0'
paths=[x.decode() for x in git('ls-tree','-r','--name-only','-z',json.loads((d/'results.json').read_text())[1]['head']).split(b'\0') if x]
assert 'Meta/tools-release.json' not in paths and not any(x.startswith('tools/') for x in paths)
lock=json.loads((w/'Meta/tools-release.json').read_text())
archive=Path(os.environ['PROBE_ARCHIVE'])
assert hashlib.sha256(archive.read_bytes()).hexdigest()==lock['sha256']
with tarfile.open(archive) as t:packed=[e.name for e in t if e.isfile()]
for label,data in [('bare',paths),('bundle',packed)]:
    (d/(label+'.paths')).write_bytes(b'\0'.join(x.encode() for x in data)+b'\0')
m=json.loads((w/'lean-report-inputs.json').read_text())
sets=dict(m['producer_scopes'],inspector_sources=m['inspector_sources']);(d/'sets.json').write_text(json.dumps(sets))
subprocess.run(['dotnet','build',d/'inventory/Inventory.csproj','-c','Release','--nologo'],check=True)
rows=json.loads(subprocess.check_output(['dotnet',d/'inventory/bin/Release/net10.0/Inventory.dll',dlls/'StrataLint.Engine.dll',d/'sets.json',d/'bare.paths',d/'bundle.paths']))
(d/'scope-inventory.json').write_text(json.dumps(rows,indent=2)+'\n')
by={r['path']:r for r in json.loads((w/'Meta/engineering-projects.json').read_text())['projects']}
lean='tools/StrataLint.Lean/StrataLint.Lean.csproj'
def descend(selected):
    all=set()
    def visit(path):
        if path in all:return
        all.add(path)
        for ref in by[path]['references']:visit(ref)
    visit(selected);return sorted(all)
deps=json.loads((dlls/'StrataLint.Scribe.deps.json').read_text());target=next(iter(deps['targets'].values()))
own={name.split('/')[0] for name,item in deps['libraries'].items() if item['type']=='project'}
actual={k.split('/')[0]:[r for r in data.get('dependencies',{}) if r in own] for k,data in target.items() if k.split('/')[0] in own}
stats={scope:{'required':len([r for r in rows if r['scope']==scope and not r['optional']]),'missing_required':[r['pattern'] for r in rows if r['scope']==scope and not r['optional'] and r['host']==0]} for scope in sets}
out=dict(scope=stats,lean_project_closure=descend(lean),all_registry=len(by),registry_absent=[p for p in by if p not in paths],scribe_published_graph=actual)
(d/'ownership.json').write_text(json.dumps(out,indent=2)+'\n')
print([(s,v['required'],len(v['missing_required'])) for s,v in stats.items()],len(out['registry_absent']),out['lean_project_closure'],actual)
