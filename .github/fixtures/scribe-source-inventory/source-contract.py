from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile
case,host,d,old,new,a=map(lambda x:Path(x).resolve(),sys.argv[1:])
d.mkdir(exist_ok=True);w=d/'host';p=case
data=json.loads((case/'host-candidate.json').read_bytes());scope='tools/StrataLint.Scribe/'
project=scope+'StrataLint.Scribe.csproj';binding='Meta/ReportProducers/scribe-published-inputs.json';schema='lean-report-inputs.json'
def run(*args,at=w,**kw):return subprocess.run(args,cwd=at,check=True,**kw)
def git(*args,at=w):return subprocess.check_output(['git',*args],cwd=at,text=True).strip()
if not w.exists():git('worktree','add','--quiet','--detach',str(w),data['base'],at=host)
assert git('rev-parse','HEAD')==data['base'] and not git('status','--porcelain')
base=data['base'];b=json.loads((p/'business.json').read_bytes());business=b['path']
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0')
if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
o=json.loads((w/binding).read_bytes());assert any(x['path']==project for x in o['sources'])
read_release=json.loads((w/'Meta/tools-release.json').read_bytes())
assert hashlib.sha256(a.read_bytes()).hexdigest()==read_release['sha256']
names=json.loads((case/'source-names.json').read_text())
owned={k:hashlib.sha256((new/k).read_bytes()).hexdigest() for k in names}
assert len(owned)==len(names)==62
digest=hashlib.sha256(b''.join(k.encode()+b'\0'+v.encode()+b'\n' for k,v in sorted(owned.items()))).hexdigest()
candidate=json.loads(json.dumps(o));candidate['compiled_project_sources_sha256']=digest
next(x for x in candidate['sources'] if x['path']==project)['sha256']=hashlib.sha256((new/project).read_bytes()).hexdigest()
assert candidate==json.loads(subprocess.check_output(['git','show',data['head']+':'+binding],cwd=host))
(d/'binding.json').write_text(json.dumps(candidate,indent=2)+'\n')
def configure(v):(w/binding).write_text(json.dumps(v,indent=2)+'\n')
def entries(names,file):
    (d/file).write_bytes(b''.join(n.encode()+b'\0' for n in names));return '--pathspec-from-file='+str(d/file)
def flag_source(name):return {**candidate,'compiled_project_sources_sha256':name}
rows=[]
def check(key,exe,paths,code,err='',compare=None,targets=None):
    if isinstance(paths,str):paths=[paths]
    changes=d/'changed';changes.write_bytes(b''.join(s.encode()+b'\0' for s in paths))
    z=subprocess.run([exe/'bin/trureturing-scribe','lean-inputs','--affected','--paths-from',changes,'--base','HEAD'],cwd=w,env=env,capture_output=True)
    (d/(key+'.stdout')).write_bytes(z.stdout);(d/(key+'.stderr')).write_bytes(z.stderr)
    assert z.returncode==code and err.encode() in z.stderr,(key,z.returncode,z.stderr[-500:])
    result=json.loads(z.stdout) if not code else None
    if compare is not None:assert result==compare,(key,result,compare)
    if targets is not None:assert len(result['targets'])==targets,(key,result)
    rows.append(dict(case=key,exit=code,diagnostic=err,targets=result['targets'] if result else None));print(key,code,len(result['targets']) if result else err,flush=True)
    return result
def clean():git('restore','--',binding,business,schema)
extracted=[]
try:
    run(sys.executable,'.github/scripts/install-tools.py','--archive',a,env=env,stdout=subprocess.DEVNULL)
    (w/business).write_bytes((p/'a.result.json').read_bytes());git('add','--',business);git('commit','--allow-empty','-qm','Anchor the real historical Evidence predecessor')
    (w/business).write_bytes((p/'b.result.json').read_bytes())
    previous=check('archive-old',old,business,0)
    configure(candidate);check('archive-candidate',new,business,0,compare=previous)
    configure(flag_source('0'*64));check('archive-bad-source-set',new,business,2,'compiled Scribe project source checksum does not match')
    configure(o);check('archive-rollback',old,business,0,compare=previous)
    clean()
    # Build a consumer fixture from the genuine archive members. Only the obsolete archive lock
    # and its own mandatory literal go away; every remaining report/input declaration is retained.
    if (w/'tools/.release-sha256').is_file():(w/'tools').rename(d/'archived-physical-tools')
    if (w/'build/tools-releases').is_dir():(w/'build/tools-releases').rename(d/'archived-tools-cache')
    with tarfile.open(a) as t:
        content=[m for m in t if m.isfile()];assert all(m.name.startswith('tools/') and '..' not in Path(m.name).parts for m in content)
        t.extractall(w,members=content,filter='data');extracted=[m.name for m in content]
    git('add','-f',entries(extracted,'materialized.z'),'--pathspec-file-nul')
    git('rm','--','Meta/tools-release.json')
    text=(w/schema).read_text();removed=[s for s in text.splitlines(True) if '"pattern": "Meta/tools-release.json"' in s]
    assert len(removed)==1; (w/schema).write_text(text.replace(removed[0],''));git('add','--',schema)
    git('commit','-qm','Project the actual historical tools members as tracked consumer inputs for isolated source cutover')
    physical=git('rev-parse','HEAD');(w/business).write_bytes((p/'b.result.json').read_bytes())
    check('materialized-complete-archive',old,business,0,compare=previous)
    with_source=[x for x in extracted if x.startswith(scope) and x.endswith('.cs')]
    assert set(with_source).issubset(owned) and len(with_source)==60
    git('rm','-q',entries(with_source,'removed-scribe.z'),'--pathspec-file-nul')
    assert not any((w/name).exists() for name in with_source)
    clean();git('commit','-qm','Remove the sixty physical historical Scribe C# source files')
    (w/business).write_bytes((p/'b.result.json').read_bytes())
    check('missing-physical-old',old,business,2,'required registration has no files after exclusions: tools/StrataLint.Scribe/**/*.cs')
    configure(candidate)
    check('compiled-substitution',new,business,0,compare=previous)
    check('binding-invalidates-projection',new,binding,0,targets=18)
    check('newly-published-source-invalidates',new,scope+'Projection/PublishedScribeInputs.cs',0,targets=18)
    check('all-compiled-sources-invalidate',new,sorted(owned),0,targets=18)
    configure(flag_source('f'*64));check('bad-source-set-without-physical',new,business,2,'compiled Scribe project source checksum does not match')
    configure(candidate);other='tools/StrataLint.Lean/StrataLint.Lean.csproj';git('rm','-q',other)
    check('foreign-project-still-required',new,business,2,'references absent input: '+other);git('restore','--staged','--worktree','--',other)
    configure(o);check('binding-only-rollback',old,business,2,'required registration has no files after exclusions: tools/StrataLint.Scribe/**/*.cs')
    clean();git('checkout','--detach',physical);(w/business).write_bytes((p/'b.result.json').read_bytes())
    check('restored-physical-inventory',old,business,0,compare=previous)
    sheet=dict(base=base,archive_sha256=read_release['sha256'],members=len(extracted),physical=len(with_source),compiled=len(owned),compiled_digest=digest,cases=rows)
    (d/'materialized.json').write_text(json.dumps({'head':physical})+'\n')
    (d/'results.json').write_text(json.dumps(sheet,indent=2)+'\n')
finally:
    # The test commits and the archived untracked inputs belong solely to this private worktree.
    git('reset','--hard','HEAD');git('checkout','--detach',base)
