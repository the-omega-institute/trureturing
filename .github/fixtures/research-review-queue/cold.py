from pathlib import Path
import hashlib,json,os,platform,subprocess,sys,tempfile
def load(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def run(*args,**kwargs):return subprocess.check_output(list(map(str,args)),**kwargs)
def put(p,data,executable=False):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data.encode() if isinstance(data,str) else data)
 if executable:p.chmod(0o755)
first='op-fuluo architecture 1 19277';second='op-fuluo quality 2 19277'
cases={'two':(first+'\n'+second+'\n',0),'unterminated':(first,0),'empty':('',0),'blank-head':('\n'+first+'\n',0),'custom-queue':(first+'\n',0),'leading-zero':('op-fuluo architecture 001 019277\n',0),'extra':(first+' unexpected\n',13),'missing-field':('op-fuluo quality 2\n',13),'bad-name':('../lane quality 1 12\n',13),'bad-round':('op-fuluo quality xx 12\n',13),'later-malformed':(first+'\nmalformed\n',13),'missing-brief':(first+'\n',11),'prepare':(first+'\n',0),'prepare-failure':(first+'\n',16),'prepare-not-executable':(first+'\n',11),'broker-fail':(first+'\n'+second+'\n',1),'retry-persisted':(first+'\n'+second+'\n',1),'queue-locked':(first+'\n',15),'global-locked':(first+'\n',15),'busy':(first+'\n',15),'empty-path':(None,11),'invalid-args':(first+'\n',10)}
def main():
 host,inputs,mode,out=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),sys.argv[3],Path(sys.argv[4]).resolve()
 bind=load(inputs/'binding.json');revision=run('git','rev-parse','HEAD',cwd=host).decode().strip();assert revision==bind[mode]
 profile='Meta/research-review-queue/mise.toml';nyx='.config/mise/conf.d/nyx-broker.toml';entry=Path('tools/scripts/agent/openproblem/pipeline/gptpro-queue.sh')
 assert not (host/entry).exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
 config=(host/profile).read_bytes();assert sha(config)==bind['profile_sha256'] and sha((host/nyx).read_bytes())==bind['broker_sha256']
 result={};guide=inputs;tool='http:trureturing-review-queue'
 with tempfile.TemporaryDirectory() as tmp:
  top=Path(tmp).resolve();repo=top/'research';repo.mkdir();outside=top/'external working directory';outside.mkdir();bins=top/'bin';cache=top/'mise'
  run('git','init','-q','-b','dev',cwd=repo);run('git','-c','commit.gpgSign=false','-c','user.name=Fixture','-c','user.email=f@invalid','commit','--allow-empty','-qm','fixture',cwd=repo)
  put(repo/nyx,(host/nyx).read_bytes());put(repo/"Meta/research-search-operator/mise.toml",(host/"Meta/research-search-operator/mise.toml").read_bytes())
  put(bins/'ps','#!/bin/sh\necho "$QUEUE_PROCESS"\n',True);put(bins/'sleep','#!/bin/sh\ntest "$1" = 0\n',True)
  if mode=='normal':put(repo/'.github/scripts/install-tools.py',(host/'.github/scripts/install-tools.py').read_bytes())
  phases=(['historical'] if mode=='normal' else [])+['selected','rollback','restored']
  for label in phases:
   rows={}
   if mode=='normal' and label in ('historical','selected'):
    pin=bind['historical_aggregate'] if label=='historical' else load(host/'Meta/tools-release.json')
    put(repo/'Meta/tools-release.json',json.dumps(pin));run(sys.executable,'-I','-B',repo/'.github/scripts/install-tools.py','--archive-only',cwd=repo)
    assert sha((repo/entry).read_bytes())==(bind['original_operator'] if label=='historical' else bind['aggregate']['entry_sha256'])
   if label!='historical':
    p=repo/profile;put(p,(inputs/'rollback.toml').read_bytes() if label=='rollback' else config)
    opt=os.environ|dict(MISE_DATA_DIR=str(cache/'data'),MISE_CACHE_DIR=str(cache/'cache'),MISE_STATE_DIR=str(cache/'state'),MISE_CEILING_PATHS=str(top),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_QUIET='1',MISE_YES='1')
    run('mise','-q','-C',p.parent,'install',tool,env=opt,cwd=outside)
    location=Path(run('mise','-C',p.parent,'where',tool,env=opt,cwd=outside).decode().strip())
    exe=location/'trureturing-review-queue'
    if label=='rollback':assert not exe.exists() and (location/'trureturing-research-search').is_file()
    else:
     arch='macos-aarch64' if platform.system()=='Darwin' else ('linux-aarch64' if platform.machine() in ('aarch64','arm64') else 'linux-x86_64')
     assert sha(exe.read_bytes())==bind['release']['platforms'][arch]['binary']
   for key,(queue,code) in cases.items():
    scratch=top/label/key;state=scratch/'state';work=scratch/'transport';q=scratch/('custom queue.txt' if key=='custom-queue' else 'gptpro-queue.txt')
    if queue is not None:put(q,queue)
    for role in ['architecture','quality']:
     if key not in ('missing-brief','prepare'):put(scratch/'briefs'/('review-op-fuluo-'+role+'.md'),(guide/('review-op-fuluo-'+role+'.md')).read_bytes())
    put(work/'carrier',(inputs/'carrier').read_bytes(),True);put(work/'listing.json',(inputs/'listing.json').read_bytes());put(work/'stream.sse',(inputs/'stream.sse').read_bytes())
    if key in ('broker-fail','retry-persisted'):
     put(work/'chat.1.rc','1');put(work/'chat.1.stderr','transport refusal\n');put(work/'stream.1.sse','data: retained\n\n')
    if key=='global-locked':(state/'gptpro.lock').mkdir(parents=True)
    if key=='queue-locked':(scratch/'gptpro-queue.lock').mkdir(parents=True)
    env=os.environ|dict(PATH=str(bins)+':'+os.environ['PATH'],OP_SCRATCH=str(scratch),OP_STATE=str(state),OP_LOCK_ROUNDS='1',OP_POLL_SECONDS='0',QUEUE_PROCESS='44 1 python3 /program/nyx.py ask /a /b' if key=='busy' else '1 0 init',NYX_CLI=str(work/'carrier'),NYX_RECONNECT_ATTEMPTS='0',FAKE_DIR=str(work),MISE_DATA_DIR=str(cache/'data'),MISE_CACHE_DIR=str(cache/'cache'),MISE_STATE_DIR=str(cache/'state'),MISE_CEILING_PATHS=str(top),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_QUIET='1',MISE_YES='1')
    if key.startswith('prepare'):
     prepare=scratch/'prepare review.sh';put(prepare,'#!/bin/sh\nprintf "%s %s %s %s\\n" "$1" "$2" "$3" "$4" >> "$OP_SCRATCH/prepared"\n'+('exit 37\n' if key=='prepare-failure' else 'cp "$REVIEW_SAMPLE" "$5"\n'),key!='prepare-not-executable')
     env.update(OP_REVIEW_PREPARE=str(prepare),REVIEW_SAMPLE=str(guide/'review-op-fuluo-architecture.md'))
    if key=='custom-queue':env['OP_GPTPRO_QUEUE']=str(q)
    argv=(['bash',repo/entry] if mode=='normal' else [exe,'--repo',repo])+(['extra'] if key=='invalid-args' else [])
    def execute():
     if label=='rollback' and mode=='joint':
      try:subprocess.run(argv,cwd=outside,env=env,timeout=30,check=False)
      except FileNotFoundError:return dict(exit=127,calls=0,remaining=q.read_text() if q.exists() else None)
      raise AssertionError('withdrawn queue executable was present')
     proc=subprocess.run(argv,cwd=outside,env=env,capture_output=True,timeout=100)
     def clean(data):return data.decode().replace(str(repo),'<repo>').replace(str(scratch),'<scratch>')
     files=sorted((scratch/'results').glob('*.out')) if (scratch/'results').is_dir() else []
     reqs={f.name:sha(json.loads(f.read_bytes())['messages'][0]['content'].encode()) for f in (scratch/'results').glob('*.request.json')}
     calls=[json.loads(l)['argv'][:-1] for l in (work/'calls.jsonl').read_text().splitlines()] if (work/'calls.jsonl').is_file() else []
     return dict(exit=proc.returncode,stdout=clean(proc.stdout),stderr=clean(proc.stderr),remaining=q.read_text() if q.exists() else None,responses={f.name:f.read_text() for f in files},requests=reqs,calls=len(calls),queue_lock=(scratch/'gptpro-queue.lock').exists(),broker_lock=(state/'gptpro.lock').exists(),prepare=(scratch/'prepared').read_text() if (scratch/'prepared').exists() else None)
    row=execute()
    if label=='rollback':
     assert row['exit']==(12 if mode=='normal' else 127) and row['remaining']==queue and row['calls']==0,(key,row)
     rows[key]=dict(exit=row['exit'],remaining=row['remaining'],calls=row['calls']);continue
    assert row['exit']==code,(label,key,row)
    if key in ('broker-fail','retry-persisted','prepare-failure','global-locked','queue-locked','busy'):assert row['remaining']==queue
    if key in ('two','unterminated','prepare','custom-queue','leading-zero'):assert row['remaining']=='' and row['stdout'].endswith('QUEUE_EMPTY\n')
    if key=='later-malformed':assert row['remaining']=='malformed\n'
    if key=='blank-head':assert row['remaining']==queue and row['calls']==0
    if row['requests']:
     for f,d in row['requests'].items():
      role='quality' if 'quality' in f else 'architecture';assert d==sha((guide/('review-op-fuluo-'+role+'.md')).read_bytes())
    if key=='retry-persisted':
     row['recovered']=execute();assert row['recovered']['exit']==0 and row['recovered']['remaining']=='' and row['recovered']['calls']==6
    rows[key]=row;print(label,key,code,row['calls'],flush=True)
   result[label]=rows
  assert result['restored']==result['selected']==bind['expected']
  if mode=='normal':assert result['historical']==bind['expected']
  else:assert not (repo/entry).exists() and not (repo/'Meta/tools-release.json').exists()
  assert (repo/profile).read_bytes()==config and sha((repo/nyx).read_bytes())==bind['broker_sha256']
 out.mkdir(parents=True,exist_ok=True);(out/'result.json').write_text(json.dumps(dict(revision=revision,profile_sha256=bind['profile_sha256'],records=result),indent=2)+'\n')
if __name__=='__main__':main()
