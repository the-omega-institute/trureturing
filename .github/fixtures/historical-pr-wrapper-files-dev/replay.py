"""Exercise the installed production readers against both host snapshots."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess

def run_catalog(host, before, after, env, out, *, runner=None):
    def run(args, data=None, local=None):
        return subprocess.run(list(map(str,args)), cwd=host, env=env if local is None else local,
                              input=data, capture_output=True)
    def git(*args):
        child=run(['git',*args])
        child.check_returncode()
        return child.stdout

    def resolve(profile, tool):
        child=run(['mise','-q','-C',str(host/profile),'exec','http:'+tool,'--','/usr/bin/which',tool])
        child.check_returncode()
        return Path(child.stdout.decode().strip())
    runtime=resolve('.', 'trureturing-compiled-judge-runtime').parent
    admission=resolve('Meta/current-admission', 'trureturing-admission')
    if runner is None:
        child=run(['mise','-q','-C',str(host/'Meta/local-gate'),'exec','http:trureturing-scribe-lean-inputs','--','/usr/bin/which','trureturing-scribe'])
        child.check_returncode()
        runner=[child.stdout.decode().strip()]
    lines=(host/'Makefile').read_text().splitlines()
    binding,=[line for line in lines if line.startswith('gate: bind_topology = ')]
    prefix='TRURETURING_ENGINEERING_PROJECT_FILES="'
    pattern=binding.split(prefix,1)[1].removesuffix('"').split(':')
    paths=[]
    for component in pattern:
        marker='$${topology_runtime%/*}/'
        assert component.startswith(marker) and '/' not in component[len(marker):],component
        paths.append(runtime/component[len(marker):])
    if not (host/'Meta/tools-release.json').is_file():
        dry=run(['make','-n','gate'])
        dry.check_returncode()
        assert 'TRURETURING_ENGINEERING_PROJECT_FILES=' in dry.stdout.decode()
    topology_env=env|{'TRURETURING_ENGINEERING_PROJECT_FILES':os.pathsep.join(map(str,paths))}
    results={}
    registration='Meta/ReportProducers/engineering-project-inventory.json'
    for side,rev in [('before',before),('after',after)]:
        binding=git('show',rev+':'+registration).decode()
        identity=json.loads(binding)['manifest_sha256']
        projects=json.loads(git('show',rev+':Meta/engineering-projects.json'))['projects']
        wanted={p['path'] for p in projects}
        request=dict(binding=binding,observed=[],other_tracked=[])
        top=run([admission,'topology-projects'],json.dumps(request).encode(),topology_env)
        top_paths=set(json.loads(top.stdout)) if top.returncode==0 else set()
        if top.returncode==0:
            assert top_paths==wanted,(len(top_paths),len(wanted),sorted(top_paths^wanted))
        # The renderer uses the host's original path set and all registrations read by this API.
        names=git('ls-tree','-rz','--name-only',rev).decode().split('\0')[:-1]
        docs={name:None for name in names}
        for name in names:
            if name.startswith('Meta/ReportProducers/') or name in ('lean-report-inputs.json','Meta/engineering-projects.json'):
                docs[name]=base64.b64encode(git('show',rev+':'+name)).decode()
        request=dict(files=docs,changes=[registration])
        rendered=run([*runner,'lean-inputs','--projection-affected','--snapshot-from','-'],json.dumps(request).encode())
        for command,child in [('admission',top),('scribe',rendered)]:
            (out/(side+'-'+command+'.stderr')).write_bytes(child.stderr)
            (out/(side+'-'+command+'.stdout')).write_bytes(child.stdout)
        results[side]=dict(revision=rev,inventory=identity,projects=len(wanted),registered=len(top_paths),
            admission=top.returncode,scribe=rendered.returncode,selection=rendered.stdout.decode().strip(),
            admission_error=top.stderr.decode().strip()[-350:],scribe_error=rendered.stderr.decode().strip()[-420:])
    (out/'readers.json').write_text(json.dumps(results,indent=2)+'\n')
    return results

from contextlib import ExitStack
from pathlib import Path
import collections,fcntl,hashlib,json,os,subprocess,sys,tempfile
local=len(sys.argv)==2
if local:
 d=Path(__file__).resolve().parent;root=d.parent;stage=d/('host-'+sys.argv[1]);out=stage/'mac';host=stage/'rehearsal-checkout'
 source=json.loads(subprocess.check_output([sys.executable,d.parent.parent/'filemap/judge/wait-descendant.py',stage/'candidate.json']))
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';source=json.loads(os.environ['FILEMAP_REPLAY'])
out.mkdir(exist_ok=True,parents=True)
def git(*args):return subprocess.check_output(['git',*args],cwd=host,text=True).strip()
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'MISE_ACTIVATE_AGGRESSIVE':'1','PYTHONDONTWRITEBYTECODE':'1'}
if local:
 env['PATH']='/opt/homebrew/bin:'+env['PATH']
 for k,v in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:env[k]=str(root/'frozen-retirement'/v)
def run(label,args):
 result=subprocess.run(['make',*args],cwd=host,env=env,capture_output=True)
 (out/(label+'.stdout')).write_bytes(result.stdout);(out/(label+'.stderr')).write_bytes(result.stderr)
 diags=sorted(l for l in result.stdout.decode().splitlines() if l.startswith('FILEMAP-'))
 rec=dict(case=label,exit=result.returncode,findings=len(diags),digest=hashlib.sha256(('\n'.join(diags)+'\n').encode()).hexdigest(),target=[s for s in diags if any(' '+f+':' in s for f in set(source['names']+source['patterns']))])
 print(label,result.returncode,len(diags),rec['target'],flush=True);return rec,diags
data={};records=[]
with ExitStack() as stack,tempfile.TemporaryDirectory(dir=out.parent) as scratch:
 if local:
  lock=stack.enter_context((d.parent/'workspace.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 initial=git('rev-parse','HEAD');assert not git('status','--porcelain');temporary=Path(scratch)
 with ExitStack() as restore:
  restore.callback(git,'switch','--quiet','--detach',initial)
  for path in [host/'tools',host/'build/tools-releases']:
   parked=temporary/path.name
   if path.exists():path.rename(parked)
   def recover(path=path,parked=parked):
    if path.exists():path.rename(parked.with_name(parked.name+'.new'))
    if parked.exists():parked.rename(path)
   restore.callback(recover)
  for mode in ('cold_original','cold_candidate','original','archive_only','candidate','rollback'):
   git('switch','--quiet','--detach',source['states'][mode])
   if mode.startswith('cold'):assert not any((host/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json'])
   engineering=json.loads((host/'Meta/engineering-projects.json').read_bytes())['projects']
   expect_registration=mode in ('original','cold_original','archive_only')
   assert sum(p['assembly']=='StrataLint.PrScript.Tests' for p in engineering)==int(expect_registration)
   if mode in ('original','candidate','rollback'):
    command=subprocess.check_output(['make','-n','pr-open','PR_WATCH_EVENTS=legacy'],cwd=host,env=env,text=True)
    assert 'chrono-pr pr-open' in command and 'tools/scripts/pr.sh' not in command
    refused=subprocess.run(['make','--no-print-directory','pr-watch','PR_WATCH_EVENTS=legacy','PR=42','HEAD_SHA=short'],
                           cwd=host,env=env,capture_output=True,timeout=90)
    assert refused.returncode==2 and json.loads(refused.stdout)['command_exit_code']==2,refused
   for label,args in [('make',['filemap-conform']),('unit',['ci-unit','UNIT=filemap'])]:
    rec,diags=run(mode+'-'+label,args);records.append(rec)
    if label=='make':data[mode]=diags
    else:assert diags==data[mode] and rec['exit']==records[-2]['exit']
   if mode.startswith('cold'):assert not (host/'tools').exists()
   else:
    expected=mode in ['original','rollback']
    for f in source['names']:assert (host/f).is_file()==expected
   if mode in ['original','candidate']:assert not diags and rec['exit']==0,(mode,records[-1])
   else:assert diags and rec['exit']!=0,(mode,records[-1])
   (out/'partial.json').write_text(json.dumps(records,indent=2)+'\n')
 old=collections.Counter(data['cold_original']);new=collections.Counter(data['cold_candidate'])
 removed=sorted((old-new).elements());assert not (new-old)
 assert len(removed)==len(source["patterns"]) and all(any(line.startswith('FILEMAP-PATTERN-EMPTY '+f+':') for line in removed) for f in source['patterns'])
 assert data['archive_only']==removed
 expected=sorted([line for name in source['names'] for line in (
     'FILEMAP-UNCLASSIFIED '+name+': tracked repository file matches no FILEMAP pattern',
     'FILEMAP-PATH-POLICY '+name+': path must match exactly one FILEMAP entry; matches=0')])
 assert data['rollback']==expected,(data['rollback'],expected)
if local:
 import sys
 sys.path.insert(0,str(d))
 from catalog_replay import run_catalog
catalog_rows={}
initial=git('rev-parse','HEAD')
try:
 for mode in ('cold_candidate','runtime_rollback','scribe_rollback','candidate'):
  git('switch','--quiet','--detach',source['states'][mode])
  folder=out/('project-catalog-'+mode);folder.mkdir(exist_ok=True)
  observed=run_catalog(host,source['base'],source['head'],env,folder)
  selected={key:{k:v[k] for k in ('inventory','projects','registered','admission','scribe','selection')} for key,v in observed.items()}
  for key,count in (('before',54),('after',53)):
   assert selected[key]['projects']==count
  if mode in ('cold_candidate','candidate'):
   assert all(x['scribe']==x['admission']==0 and x['selection']=='true' and x['registered']==x['projects'] for x in selected.values()), observed
  elif mode=='runtime_rollback':
   assert selected['before']['scribe']==selected['before']['admission']==0 and selected['after']['scribe']==2 and selected['after']['admission']!=0,observed
  else:
   assert all(x['scribe']==2 and x['admission']==0 for x in selected.values()),observed
  catalog_rows[mode]=selected
finally:
 git('switch','--quiet','--detach',initial)
assert catalog_rows['cold_candidate']==catalog_rows['candidate']
result=dict(base=source['base'],head=source['head'],rollback=source['rollback'],rows=records,removed=removed,restored_archive=data['rollback'],project_catalogs=catalog_rows)
p=out/'results.part';p.write_text(json.dumps(result,indent=2)+'\n');p.replace(out/'results.json')
