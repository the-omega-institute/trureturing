from pathlib import Path
import hashlib,json,os,subprocess,sys,tarfile
case=Path(sys.argv[1]).resolve();host=Path(sys.argv[2]).resolve();archive=Path(sys.argv[3]).resolve();source=Path(sys.argv[4]).resolve();d=Path(sys.argv[5]).resolve();d.mkdir(parents=True,exist_ok=True)
w=d/'consumer';w.mkdir(exist_ok=True)
commit=json.loads((case/'host-candidate.json').read_text())['head']
def cmd(*a,cwd=w):return subprocess.check_output(a,cwd=cwd,text=True).strip()
def git(*a):return cmd('git',*a)
git('init','-q');git('config','user.name','Scribe inventory replay');git('config','user.email','replay@users.noreply.github.com')
schema='Meta/engineering-projects.json'; bind='Meta/ReportProducers/scribe-published-inputs.json'
project='tools/StrataLint.Scribe/StrataLint.Scribe.csproj';lock='tools/StrataLint.Scribe/packages.lock.json';lean='tools/StrataLint.Lean/StrataLint.Lean.csproj'
def read_host(path):return subprocess.check_output(['git','show',commit+':'+path],cwd=host)
assert hashlib.sha256(archive.read_bytes()).hexdigest()==json.loads(read_host('Meta/tools-release.json'))['sha256']
def write(path,data):
    f=w/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(data)
for f in [schema,bind,'Meta/ReportProducers/scribe-content.json','lean-report-inputs.json']:write(f,read_host(f))
with tarfile.open(archive) as t:
    for member in t.getmembers():
        if member.isfile() and member.name.endswith(('.cs','.csproj')):write(member.name,t.extractfile(member).read())
assert not (w/'Meta/tools-release.json').exists() and not (w/'build/tools-releases').exists()
spec=json.loads(read_host(bind))
assert len(spec['sources'])==3 and [x['path'] for x in spec['sources']][1:]==[project,lock]
for entry in spec['sources']:
    assert hashlib.sha256((source/entry['path']).read_bytes()).hexdigest()==entry['sha256']
def binding(x):write(bind,(json.dumps(x,indent=2)+'\n').encode())
binding(spec)
git('add','--all')
if git('status','--porcelain'):git('commit','-qm','Observe the 54 real project declarations and actual compiled inputs from the locked historical source archive')
build=d/'probe-src';build.mkdir(exist_ok=True)
for n in ['Program.cs','ProjectInventory.csproj']:(build/n).write_bytes((case/n).read_bytes())
subprocess.run(['dotnet','build',str(build/'ProjectInventory.csproj'),'-c','Release','-o',str(d/'compiled'),'-p:ScribeInstall='+str(source)],cwd=build,check=True)
expected=len(json.loads((w/schema).read_text())['projects'])
assert len(list((w/'tools').rglob('*.csproj')))==expected==54
dll=d/'compiled/ProjectInventory.dll'
rows=[]
def test(label,mode,exit,error=''):
    r=subprocess.run(['dotnet',dll,w,mode],capture_output=True)
    (d/(label+'.stdout')).write_bytes(r.stdout);(d/(label+'.stderr')).write_bytes(r.stderr)
    assert r.returncode==exit and error.encode() in r.stderr,(label,r.returncode,r.stderr)
    info=json.loads(r.stdout) if r.returncode==0 else None
    row=dict(name=label,exit=r.returncode,error=error,count=None if not info else info['registered'],physical=None if not info else info['localProjectCount'],closure=None if not info else len(info['inputs']))
    rows.append(row); print(row,flush=True);return info
ref=test('historical-physical-projects','historical',0)
own=(w/project).read_bytes();ext=(w/lean).read_bytes()
try:
    git('rm','-q',project)
    test('historical-missing-scribe-project','historical',2,'registered engineering project is absent: '+project)
    candidate=test('actual-published-project','published',0)
    assert candidate['registered']==ref['registered']==54 and candidate['localProjectCount']==53 and candidate['inputs']==ref['inputs']
    bad=json.loads(json.dumps(spec)); next(s for s in bad['sources'] if s['path']==project)['sha256']='0'*64;binding(bad)
    test('incorrect-project-binding','published',2,'published Scribe source checksum does not match: '+project)
    binding(spec)
    git('rm','-q',lean)
    test('missing-other-project','published',2,'registered engineering project is absent: '+lean)
    bad=json.loads(json.dumps(spec));next(s for s in bad['sources'] if s['path']==project)['path']=lean;binding(bad)
    test('foreign-project-claim','published',2,'unknown or duplicate published Scribe source: '+lean)
    binding(spec);write(lean,ext);git('add',lean)
    write(project,own);git('add',project)
    restored=test('historical-rollback','historical',0); assert restored==ref
finally:
    binding(spec);write(lean,ext);write(project,own);git('add',project,lean,bind)
assert not git('status','--porcelain')
(d/'comparison.json').write_text(json.dumps(rows,indent=2)+'\n')
