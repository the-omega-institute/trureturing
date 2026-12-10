"""Replay the public preregistration filer from the host with independent rollback."""
import ast
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
import tempfile
PROFILE='Meta/prereg-filing/mise.toml'
GUIDE='skills/autonomous-research/SKILL.md'
TOOL='http:trureturing-file-prereg'
SLUG='the-omega-institute/trureturing'
def sha(data):return hashlib.sha256(data).hexdigest()
def get(p):return json.loads(p.read_bytes())
def save(p,v):p.parent.mkdir(exist_ok=True,parents=True);p.write_text(json.dumps(v,indent=2)+'\n')
def raw(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def file(repo,path,rev):return raw('gh','api','-H','Accept: application/vnd.github.raw+json',f'repos/{repo}/contents/{path}?ref={rev}').decode()
def gh_control():return "import hashlib\nimport json\nimport os\nfrom pathlib import Path\nimport sys\na=sys.argv[1:];case=os.environ['CASE'];dest=Path(os.environ['EVIDENCE'])\nissues=[json.loads(p.read_bytes()) for p in sorted(Path(os.environ['OBS']).glob('[0-9]*.json'))]\nassert a[:1]==['issue'] and a[2:4]==['-R','the-omega-institute/trureturing']\nwhich=a[1]\nif which=='list':\n    assert a[4:7]==['--state','all','--search'] and a[8:]==['--limit','1000','--json','number,title']\n    item,=[v for v in issues if a[7]==v['title']+' in:title']\n    call={'op':'search','number':item['number']}\nelse:\n    assert which=='create' and a[4]=='--title' and a[6]=='--body-file'\n    item,=[v for v in issues if a[5]==v['title']]\n    content=Path(a[7]).read_bytes()\n    assert content==item['body'].encode(),(len(content),len(item['body'].encode()))\n    call={'op':'create','number':item['number'],'body':hashlib.sha256(content).hexdigest()}\nwith (dest/'calls.jsonl').open('a') as f:print(json.dumps(call),file=f)\nif which=='list':\n    if case=='search-error':sys.exit(8)\n    if case=='changed' and item['number']==19798:Path(os.environ['OP_PENDING'],'prereg-fu.md').write_text('edited while validating')\n    if case=='malformed-list':print('{}')\n    else:print(json.dumps([{'number':item['number'],'title':item['title']}] if ('duplicate-closed'==case and item['number']==19026 or 'duplicate-open'==case and item['number']==19798) else []))\nelif case=='partial' and item['number']==19798:sys.exit(9)\nelif case=='ambiguous':print('created issue but response was unavailable')\nelse:print(item['url'])\n"
cases={'new':0,'existing':0,'duplicate-closed':14,'duplicate-open':14,'partial':16,'retry-after-partial':0,'changed':14,'locked':14,'missing':11,'placeholder':13,'backticks':13,'bad-key':13,'twice':14,'bad-map':13,'search-error':16,'malformed-list':13,'ambiguous':16}
def run(area,cmd,env,history):
    table={}
    for case,exit in cases.items():
        temp=area/case;pending=temp/'pending';post=pending/'post';post.mkdir(parents=True)
        files={}
        for k,v in history.items():
            path=pending/f'prereg-{k}.md';path.write_text(v['body']);files[path.name]=v['title']
        (post/'titles.tsv').write_text(''.join(k+'\t'+v+'\n' for k,v in files.items()))
        state=post/'issues.tsv';args=['fu:fu','mo:mo']
        if case in ['existing','retry-after-partial']:
            state.write_text('fu\t19026\n'+('mo\t19798\n' if case=='existing' else ''))
        if case=='locked':(post/'issues.lock').mkdir()
        if case=='missing':(pending/'prereg-mo.md').unlink()
        if case in ['placeholder','backticks']:(pending/'prereg-mo.md').write_text('LEAN_BLOCK' if case=='placeholder' else 'empty ` \t`')
        if case=='bad-key':args[1]='../bad:mo'
        if case=='twice':args[1]='fu:mo'
        if case=='bad-map':state.write_text('historic\tnot-an-issue\n')
        child=env|dict(OP_PENDING=str(pending),CASE=case,EVIDENCE=str(temp))
        proc=subprocess.run([*map(str,cmd),*args],env=child,cwd=env['CHECKOUT'],capture_output=True)
        (temp/'stdout').write_bytes(proc.stdout);(temp/'stderr').write_bytes(proc.stderr)
        rows=[json.loads(l) for l in (temp/'calls.jsonl').read_text().splitlines()] if (temp/'calls.jsonl').is_file() else []
        mapping=state.read_text() if state.is_file() else None
        reason=proc.stderr.decode().strip().replace(str(pending),'$PENDING')
        assert proc.returncode==exit,(case,proc.returncode,reason)
        assert (post/'issues.lock').exists()==(case=='locked')
        if case in ['new','retry-after-partial','existing']:assert mapping=='fu\t19026\nmo\t19798\n'
        if case=='partial':assert mapping=='fu\t19026\n'
        if case in ['duplicate-closed','duplicate-open','changed','locked','missing','placeholder','backticks','bad-key','twice','bad-map','search-error','malformed-list','existing']:assert not any(e['op']=='create' for e in rows)
        table[case]=dict(exit=proc.returncode,calls=rows,stdout=proc.stdout.decode(),diagnostic=reason,mapping=mapping)
    (area/'result.json').write_text(json.dumps(table,indent=2)+'\n');return table

def install(root,exe,env):
    scope=root/Path(PROFILE).parent
    raw('mise','-C',scope,'install',TOOL,env=env,cwd=root)
    actual=Path(raw('mise','-C',scope,'which','--tool',TOOL,exe,env=env,cwd=root).decode().strip())
    return sha(actual.read_bytes())
def snapshots(obs,examples):
    obs.mkdir()
    for key,num in examples.items():
        saved=json.loads(raw('gh','issue','view',num,'-R',SLUG,'--json','number,title,body,url,state'))
        assert saved['url']==f'https://github.com/{SLUG}/issues/{num}' and saved['number']==num
        save(obs/f'{num}.json',saved)
    shim=obs/'bin/gh';shim.parent.mkdir();shim.write_text('#!'+sys.executable+'\n'+gh_control());shim.chmod(0o755)
def qualifier(host,out,pins,mode,obs):
    host=host.resolve();out.mkdir(exist_ok=True,parents=True)
    rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip()
    assert rev==pins[mode] and not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    current=(host/PROFILE).read_bytes();manual=pins['manual'];guide=(host/GUIDE).read_text()
    assert guide.count('`'+manual['command']+'`')==1 and manual['url'] in guide
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        t=Path(name);root=t/'checkout';root.mkdir()
        raw('git','init','--quiet',root);raw('git','-C',root,'remote','add','origin','https://github.com/'+SLUG+'.git')
        path=root/manual['entry'];path.parent.mkdir(parents=True);toolrepo=SLUG+'-tools'
        original=file(toolrepo,manual['entry'],pins['aggregate']['source_sha']);path.write_text(original)
        common=manual['entry'].rsplit('/',1)[0]+'/common.py';(root/common).write_text(file(toolrepo,common,pins['aggregate']['source_sha']))
        env=os.environ|dict(CHECKOUT=str(root),OP_SCRATCH=str(t),OBS=str(obs),PATH=str(obs/'bin')+os.pathsep+os.environ['PATH'],MISE_DATA_DIR=str(t/'data'),MISE_CACHE_DIR=str(t/'cache'),MISE_STATE_DIR=str(t/'state'),MISE_CEILING_PATHS=str(t.parent),MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
        # Component downloads use the real GitHub CLI; the replay captures only issue requests.
        installenv=env|dict(PATH=os.environ['PATH'])
        history={key:get(obs/f'{num}.json') for key,num in pins['samples'].items()}
        def phase(label,cmd):
            dest=out/label;dest.mkdir(parents=True,exist_ok=True);res=run(dest,cmd,env,history)
            assert res==pins['original'],[(k,v) for k,v in res.items() if v!=pins['original'].get(k)]
            return res
        public=[sys.executable,path];base=phase('historical',public)
        profile=root/PROFILE;profile.parent.mkdir(parents=True);profile.write_bytes(current)
        platform_id='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
        selected=install(root,'trureturing-file-prereg',installenv);assert selected==pins['release']['platforms'][platform_id]['binary']
        args=shlex.split(manual['command']);idx=args.index('trureturing-file-prereg');direct=args[:idx+1]
        direct[2]=str(root/direct[2]);direct[direct.index('$PWD')]=str(root)
        updated=file(toolrepo,manual['entry'],manual['head']);old=next(n for n in ast.parse(original).body if isinstance(n,ast.FunctionDef) and n.name=='main')
        removed=''.join(original.splitlines(keepends=True)[old.body[0].lineno-1:old.end_lineno]);assert updated.count(removed)==1
        path.write_text(updated.replace(removed,'    raise RuntimeError("old filing implementation withdrawn")\n'))
        assert phase('selected',direct)==phase('stages/selected',public)==base
        profile.write_text(pins['previous_profile']);rolled=install(root,'trureturing-final-ci',installenv)
        assert rolled==pins['previous_release']['platforms'][platform_id]['binary'] and rolled!=selected
        refusals={}
        for label,cmd in [('guide',direct),('public',public)]:
            target=out/'rollback'/label;target.mkdir(parents=True)
            pending=target/'pending';post=pending/'post';post.mkdir(parents=True)
            (pending/'prereg-fu.md').write_text(history['fu']['body']);(post/'titles.tsv').write_text('prereg-fu.md\t'+history['fu']['title']+'\n');(post/'issues.tsv').write_text('existing\t9\n')
            p=subprocess.run([*map(str,cmd),'fu:fu'],env=env|dict(OP_PENDING=str(pending),CASE='new',EVIDENCE=str(target)),cwd=root,capture_output=True)
            (target/'stderr').write_bytes(p.stderr);(target/'stdout').write_bytes(p.stdout)
            assert p.returncode!=0 and not (target/'calls.jsonl').exists() and (post/'issues.tsv').read_text()=='existing\t9\n' and not (post/'issues.lock').exists(),(label,p.stderr,p.returncode)
            refusals[label]=p.returncode
        profile.unlink();path.write_text(updated);assert phase('restored/previous-public',public)==base
        profile.write_bytes(current);assert install(root,'trureturing-file-prereg',installenv)==selected
        assert phase('restored/issued',direct)==base
        result=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=refusals,normal=base,inputs={PROFILE:sha(current),GUIDE:sha((host/GUIDE).read_bytes())},arch=platform.machine(),system=platform.system())
        save(out/'result.json',result);verify_one(result,out);return result
def verify_one(row,out):
    assert len(row['normal'])==17 and row['selected']!=row['rolled'] and set(row['rollback'])=={'guide','public'}
    for label in ('historical','selected','stages/selected','restored/previous-public','restored/issued'):
        phase=out/label;assert get(phase/'result.json')==row['normal']
        for case,data in row['normal'].items():
            d=phase/case;mapping=d/'pending/post/issues.tsv';assert (mapping.read_text() if mapping.exists() else None)==data['mapping']
            assert (d/'stdout').read_text()==data['stdout']
            lines=(d/'calls.jsonl').read_text().splitlines() if (d/'calls.jsonl').is_file() else []
            assert [json.loads(l) for l in lines]==data['calls']
    for label,code in row['rollback'].items():
        assert code!=0 and (out/'rollback'/label/'pending/post/issues.tsv').read_text()=='existing\t9\n'
def verify_evidence(row,out):
    joint=get(out/'joint/result.json');assert row['selected']==joint['selected'] and row['inputs'][PROFILE]==joint['inputs'][PROFILE] and row['normal']==joint['normal']
    verify_one(row,out);verify_one(joint,out/'joint')
def main():
    host,joint,binding,out=(Path(x).resolve() for x in sys.argv[1:]);pins=get(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        obs=Path(temp)/'snapshots';snapshots(obs,pins['samples'])
        first=qualifier(host,out,pins,'normal',obs);qualifier(joint,out/'joint',pins,'joint',obs);verify_evidence(first,out)
if __name__=='__main__':main()
