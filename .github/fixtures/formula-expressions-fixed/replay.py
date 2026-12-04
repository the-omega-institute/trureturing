"""Run the historical Evidence and three formula inputs through all three real Make bindings."""
import hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
if len(sys.argv)==1:
    host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
    base,head,back=(os.environ[k] for k in ('TEST_HOST_BASE','TEST_HOST_CANDIDATE','TEST_HOST_ROLLBACK'))
else:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();base,head,back=sys.argv[3:6]
out.mkdir(parents=True,exist_ok=True)
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'SCRIBE_DOTNET':str(Path(shutil.which('dotnet')).resolve()),
    'GIT_AUTHOR_NAME':'Formula fixture','GIT_AUTHOR_EMAIL':'fixture@localhost','GIT_COMMITTER_NAME':'Formula fixture','GIT_COMMITTER_EMAIL':'fixture@localhost',
    'MSBUILDDISABLENODEREUSE':'1','DOTNET_CLI_USE_MSBUILD_SERVER':'0','UseSharedCompilation':'false'}
for var,sub in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:
    env[var]=str(out.parent/sub)
def git(*args,index=None,data=None):
    e=env if index is None else env|{'GIT_INDEX_FILE':str(index)}
    return subprocess.check_output(['git',*args],cwd=host,env=e,input=data)
def oid(*args,**kw):return git(*args,**kw).decode().strip()
def save(file,row):
    tmp=file.with_suffix('.part');tmp.write_text(json.dumps(row,indent=2)+'\n');tmp.replace(file)
def sha(blob):return hashlib.sha256(blob).hexdigest()
assert oid('rev-parse',head+'^')==base and oid('diff','--name-only',head,back)=='Makefile'
path='Evidence/D5/S1/Words/BasePhiNegativePrefixTrident.result.json'
original=git('show',base+':'+path)
cases=[
  ('historical',None,[]),
  ('valid',{'formula':'sqrt(a*b)/c','refs':{'a':1,'b':1,'c':1}},[]),
  ('historical-refusal',{'formula':'sqrt@5','refs':{}},["illegal formula character '@'"]),
  ('ordered-refusals',[{'formula':'sqrt(1','refs':{}},{'formula':'x+2','refs':{}},{'formula':3,'refs':{}},{'formula':None}],
   ['formula and refs must be string/object','sqrt is missing a closing parenthesis','unbound formula ref x']),
]
rows=[]
for mode,revision in [('original',base),('candidate',head),('rollback',back)]:
    assert git('show',revision+':'+path)==original
    for label,extra,expected in cases:
        prefix=out/(mode+'-'+label);marker=prefix.with_suffix('.commit')
        base_data=json.loads(original);assert 'rule_fixture' not in base_data
        if extra is None:
            data=original;fixture=revision
        else:
            base_data['rule_fixture']=extra
            data=(json.dumps(base_data,ensure_ascii=False,sort_keys=True)+'\n').encode()
            if marker.exists():fixture=marker.read_text().strip()
            else:
                index=out/'fixture.index'
                oid('read-tree',revision,index=index);blob=oid('hash-object','-w','--stdin',data=data)
                oid('update-index','--cacheinfo','100644,'+blob+','+path,index=index)
                tree=oid('write-tree',index=index)
                fixture=oid('commit-tree',tree,'-p',revision,'-m','Exercise a committed historical formula input')
                marker.write_text(fixture+'\n')
            assert oid('rev-parse',fixture+'^')==revision
        assert git('show',fixture+':'+path)==data
        record=prefix.with_suffix('.json')
        if record.exists():
            row=json.loads(record.read_bytes());assert row['commit']==fixture and row['input']==sha(data)
        else:
            assert not oid('status','--porcelain')
            git('switch','--quiet','--detach',fixture)
            assert not oid('status','--porcelain') and (host/path).read_bytes()==data
            with prefix.with_suffix('.stdout').open('wb') as so,prefix.with_suffix('.stderr').open('wb') as se:
                proc=subprocess.run(['make','test','BASE=HEAD'],cwd=host,env=env,stdout=so,stderr=se)
            lines=prefix.with_suffix('.stdout').read_bytes().splitlines()
            docs=[json.loads(l) for l in lines if l.startswith(b'{"executed"')]
            if len(docs)!=1:raise ValueError((mode,label,proc.returncode,prefix.with_suffix('.stderr').read_text(errors='replace')[-2000:]))
            doc,=docs;assert 'SL-015' in doc['executed']
            errors=[x['Message'] for x in doc['diagnostics'] if x['RuleId']['Value']=='SL-015' and x['Path']==path]
            assert errors==expected and proc.returncode==(2 if expected else 0),(mode,label,errors,proc.returncode)
            row=dict(mode=mode,revision=revision,commit=fixture,case=label,input=sha(data),errors=errors,exit=proc.returncode,
                     admission=sha(json.dumps(doc,sort_keys=True,ensure_ascii=False,separators=(',',':')).encode()),
                     plans=[l.decode() for l in lines if l.startswith(b'CI_PR_LEAN ')])
            save(record,row);print(mode,label,row['exit'],row['admission'],flush=True)
        rows.append(row)
for label,_,_ in cases:
    group=[{k:v for k,v in row.items() if k not in ('mode','revision','commit')} for row in rows if row['case']==label]
    assert len(group)==3 and group[0]==group[1]==group[2],group
assert not oid('status','--porcelain')
git('switch','--quiet','--detach',base)
save(out/'results.json',rows)
