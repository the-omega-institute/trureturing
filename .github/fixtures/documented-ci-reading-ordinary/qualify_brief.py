"""Exercise the existing post-B updater with each independently installed release."""
import ast
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile

PROFILE='Meta/final-ci-body/mise.toml'
CI_PROFILE='Meta/final-ci-reading/mise.toml'
GUIDE='skills/autonomous-research/SKILL.md'
SCRIBE='http:trureturing-scribe-final-ci-body'
CI='http:trureturing-final-ci'
PREFIX='tools/scripts/agent/openproblem/'
SLUG='the-omega-institute/trureturing'
def sha(data):return hashlib.sha256(data).hexdigest()
def get(p):return json.loads(p.read_bytes())
def save(p,x):p.parent.mkdir(exist_ok=True,parents=True);p.write_text(json.dumps(x,indent=2)+'\n')
def raw(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def read_file(repo,p,ref):
    return raw('gh','api','-H','Accept: application/vnd.github.raw+json',f'repos/{repo}/contents/{p}?ref={ref}')
def install(root,profile,tool,name,env):
    d=root/Path(profile).parent
    raw('mise','-C',d,'install',tool,cwd=root,env=env)
    executable=Path(raw('mise','-C',d,'which','--tool',tool,name,cwd=root,env=env).decode().strip())
    return executable
def snapshots(directory,pins):
    directory.mkdir()
    for number,record in pins['examples'].items():
        pr=json.loads(raw('gh','pr','view',number,'-R',SLUG,'--json','url,headRefOid,body'))
        assert pr['headRefOid']==record['head'] and pr['url']==record['pr']
        save(directory/(number+'.json'),pr)
        body=raw('gh','pr','view',number,'-R',SLUG,'--json','body','-q','.body')
        assert sha(body)==record['inputs']['-gh-body.md']
        (directory/(number+'-gh-body.md')).write_bytes(body)
        workflow=record['workflow'].rsplit('/',1)[1]
        runs=raw('gh','run','list','-R',SLUG,'--commit',pr['headRefOid'],'--event','pull_request','--json','databaseId,conclusion,status,name')
        (directory/(number+'-runs.json')).write_bytes(runs)
        first=next(r for r in json.loads(runs) if r['name']=='CI' and r['status']=='completed')
        assert str(first['databaseId'])==workflow
        w=json.loads(raw('gh','run','view',workflow,'-R',SLUG,'--json','headSha,event,conclusion,jobs,url'))
        assert w['headSha']==pr['headRefOid'] and w['event']=='pull_request' and w['url']==record['workflow']
        jobs={j['name']:j for j in w['jobs']}
        assert all(jobs[n]['conclusion']=='success' and jobs[n]['databaseId']==record[n] for n in ('required','current'))
        save(directory/(number+'-run.json'),w)
        log=raw('gh','api','--allow-escape-sequences',f"repos/{SLUG}/actions/jobs/{record['current']}/logs")
        assert sha(log)==record['inputs']['-current.log'];(directory/(number+'-current.log')).write_bytes(log)
def stub_contents():
    return 'import json\nimport os\nfrom pathlib import Path\nimport shutil\nimport sys\n\narea = Path(os.environ[\'OBS\'])\nnumber = os.environ[\'NUMBER\']\ncase = os.environ[\'CASE\']\ntarget = Path(os.environ[\'OUTPUT\'])\nargs = [arg for arg in sys.argv[1:] if arg != \'--allow-escape-sequences\']\nwith (target/\'calls.jsonl\').open(\'a\') as f:\n    print(json.dumps(args),file=f)\npr = json.loads((area/(number+\'.json\')).read_bytes())\nrun = json.loads((area/(number+\'-run.json\')).read_bytes())\nrun_id = run[\'url\'].split(\'/\')[-1]\njobs = {j[\'name\']:j for j in run[\'jobs\']}\nslug=\'the-omega-institute/trureturing\'\nif args == [\'run\',\'list\',\'--commit\',pr[\'headRefOid\'],\'--event\',\'pull_request\',\'--json\',\'databaseId,conclusion,status,name\',\'-R\',slug]:\n    sys.stdout.buffer.write(b\'[]\' if case==\'no-run\' else (area/(number+\'-runs.json\')).read_bytes())\nelif args == [\'run\',\'view\',run_id,\'--json\',\'jobs\',\'-R\',slug]:\n    if case==\'not-green\':jobs[\'required\'][\'conclusion\']=\'failure\'\n    print(json.dumps({\'jobs\':run[\'jobs\']}))\nelif args == [\'api\',f"repos/{slug}/actions/jobs/{jobs[\'current\'][\'databaseId\']}/logs"]:\n    sys.stdout.buffer.write(b\'raw log without rules\\n\' if case==\'no-rules\' else (area/(number+\'-current.log\')).read_bytes())\nelif args == [\'pr\',\'view\',number,\'--json\',\'headRefOid\',\'-q\',\'.headRefOid\',\'-R\',slug]:\n    print(\'f\'*40 if case==\'head-drift\' else pr[\'headRefOid\'])\nelif args == [\'pr\',\'view\',number,\'--json\',\'body\',\'-q\',\'.body\',\'-R\',slug]:\n    sys.stdout.buffer.write(b\'Verification attribution: unchanged\\n\' if case==\'no-pending\' else (area/(number+\'-gh-body.md\')).read_bytes())\nelif args[:6] == [\'pr\',\'edit\',number,\'-R\',slug,\'--body-file\'] and len(args)==7:\n    shutil.copyfile(args[-1],target/\'edited.md\')\nelse:\n    raise SystemExit(\'unexpected gh arguments \'+repr(args))\n'
def prepare(root,pins,public):
    entry=pins['manual']['entry']
    for f in ('briefgen/common.py','chains/runtime.py','briefgen/ci_body_final.py'):
        original=read_file('the-omega-institute/trureturing-tools',PREFIX+f,pins['aggregate']['source_sha'])
        dest=root/(PREFIX+f);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(original)
    program=root/entry
    if public:
        original=program.read_text()
        cast=read_file('the-omega-institute/trureturing-tools',entry,pins['manual']['head']).decode()
        fn,=[n for n in ast.parse(original).body if isinstance(n,ast.FunctionDef) and n.name=='main']
        removed=''.join(original.splitlines(keepends=True)[fn.body[0].lineno-1:fn.end_lineno]);assert cast.count(removed)==1
        program.write_text(cast.replace(removed,'    raise RuntimeError("withdrawn aggregate reader and renderer")\n'))
    raw('git','init','--quiet',root);raw('git','-C',root,'remote','add','origin','https://github.com/'+SLUG+'.git')
def replay(out,root,obs,program,pins,env,*,rollback=0):
    out.mkdir(parents=True,exist_ok=True);cases={}
    lengths={'accepted-19277':0,'accepted-19447':0,'no-run':1,'not-green':1,'no-rules':13,'head-drift':13,'no-pending':1}
    if rollback:lengths={'accepted-19277':0}
    for case,code in lengths.items():
        num='19447' if case=='accepted-19447' else '19277';row=pins['examples'][num]
        target=out/case;target.mkdir();st=target/'state';st.mkdir()
        child=env|dict(OP_SCRATCH=str(root),OP_STATE=str(st),CASE=case,NUMBER=num,OBS=str(obs),OUTPUT=str(target),PATH=str(obs/'bin')+os.pathsep+env['PATH'])
        p=subprocess.run([*map(str,program),num,row['head']],cwd=root,env=child,capture_output=True,timeout=120)
        (target/'stdout').write_bytes(p.stdout);(target/'stderr').write_bytes(p.stderr)
        events=target/'calls.jsonl';calls=[json.loads(l)[:2] for l in events.read_text().splitlines()] if events.exists() else []
        path=target/'edited.md';saved=st/f'ci-body-{num}.md';assert path.is_file()==saved.is_file()
        if rollback:
            assert p.returncode!=0 and not saved.exists() and ['pr','edit'] not in calls,(program,p.returncode,p.stderr,calls)
        else:
            expected=pins['original'][case]
            assert p.returncode==code and p.stdout.decode().strip()==expected['stdout'] and p.stderr.decode().strip()==expected['stderr'] and calls==expected['calls'],(case,p.returncode,p.stderr,calls)
            assert (sha(path.read_bytes()) if path.is_file() else None)==expected['edited']
            if saved.exists():assert saved.read_bytes()==path.read_bytes()
        cases[case]=dict(exit=p.returncode,stdout=sha(p.stdout),stderr=sha(p.stderr),edited=sha(path.read_bytes()) if path.exists() else None,calls=calls)
    return cases
def qualifier(host,out,pins,mode,obs):
    host=host.resolve();out.mkdir(parents=True,exist_ok=True);arch='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
    rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip()
    assert rev==pins[mode] and not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    manual=pins['manual'];guide=(host/GUIDE).read_text()
    assert guide.count('`'+manual['command']+'`')==1 and manual['url'] in guide
    before={key:(host/key).read_bytes() for key in [CI_PROFILE,PROFILE]}
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        temp=Path(name);old=temp/'original';selected=temp/'public';prepare(old,pins,False);prepare(selected,pins,True)
        for key,value in before.items():
            dest=selected/key;dest.parent.mkdir(parents=True);dest.write_bytes(value)
        env=os.environ|dict(MISE_DATA_DIR=str(temp/'data'),MISE_CACHE_DIR=str(temp/'cache'),MISE_STATE_DIR=str(temp/'state'),MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join(map(str,[host,selected])),MISE_CEILING_PATHS=str(temp.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
        original=[sys.executable,old/manual['entry']];wrapper=[sys.executable,selected/manual['entry']]
        args=shlex.split(manual['command']);assert args[-2:]==['PR','HEAD']
        args=args[:-2];args[args.index('$PWD')]=str(selected)
        direct=[args[0],args[1],str(selected/args[2]),*args[3:]]
        def identities():
            ci=install(selected,CI_PROFILE,CI,'trureturing-final-ci',env);p=install(selected,PROFILE,SCRIBE,'trureturing-scribe',env)
            return {'ci':sha(ci.read_bytes()),'binary':sha(p.read_bytes()),'assembly_sha256':sha((p.parent/'StrataLint.Scribe.dll').read_bytes())}
        identity=identities();ci=pins['ci']['platforms'][arch];sc=pins['release']['platforms'][arch]
        assert identity=={'ci':ci['binary'],'binary':sc['binary'],'assembly_sha256':sc['assembly_sha256']}
        historical=replay(out/'historical',old,obs,original,pins,env)
        actual=replay(out/'selected',selected,obs,direct,pins,env)
        boundary=replay(out/'stages/selected',selected,obs,wrapper,pins,env)
        assert historical==actual==boundary
        rolls={}
        for key,which in [(CI_PROFILE,'ci'),(PROFILE,'scribe')]:
            (selected/key).write_text(pins['previous'][which])
            if which=='ci':
                cur=install(selected,key,CI,'trureturing-ci-check',env);assert sha(cur.read_bytes())!=identity['ci']
            else:
                cur=install(selected,key,SCRIBE,'trureturing-scribe',env);assert sha((cur.parent/'StrataLint.Scribe.dll').read_bytes())==pins['previous_scribe']['platforms'][arch]['assembly_sha256']
            rolls[which]={}
            for name,cmd in [('guide',direct),('public',wrapper)]:
                rolls[which][name]=replay(out/'rollback'/which/name,selected,obs,cmd,pins,env,rollback=1)
            (selected/key).write_bytes(before[key]);assert identities()==identity
            restored=replay(out/'restored'/which,selected,obs,direct,pins,env)
            assert restored==historical
        result=dict(revision=rev,system=platform.system(),arch=platform.machine(),inputs={key:sha(value) for key,value in before.items()},selected={k:identity[k] for k in ('binary','assembly_sha256')},ci=identity['ci'],normal=actual,rollback=rolls,mode=mode)
        save(out/'result.json',result);verify_one(result,out);return result
def verify_one(record,path):
    assert len(record['normal'])==7
    for phase in ['historical','selected','stages/selected','restored/ci','restored/scribe']:
        for case,row in record['normal'].items():
            box=path/phase/case
            assert sha((box/'stdout').read_bytes())==row['stdout'] and sha((box/'stderr').read_bytes())==row['stderr']
            edited=box/'edited.md'
            assert (sha(edited.read_bytes()) if edited.exists() else None)==row['edited']
            assert row['calls'].count(['pr','edit'])==int(edited.exists())
    for who,family in record['rollback'].items():
        for route,payload in family.items():
            box=path/'rollback'/who/route/'accepted-19277';row=payload['accepted-19277']
            assert row['exit']!=0 and row['edited']==None and ['pr','edit'] not in row['calls'] and sha((box/'stderr').read_bytes())==row['stderr']
def verify_evidence(record,path):
    joint=get(path/'joint/result.json')
    assert joint['inputs']==record['inputs'] and joint['normal']==record['normal'] and joint['ci']==record['ci']
    verify_one(record,path);verify_one(joint,path/'joint')
def main():
    host,joint,binding,out=map(lambda arg:Path(arg).resolve(),sys.argv[1:]);pins=get(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        obs=Path(name)/'obs';snapshots(obs,pins);stub=obs/'bin/gh';stub.parent.mkdir();stub.write_text('#!'+sys.executable+'\n'+stub_contents());stub.chmod(0o755)
        first=qualifier(host,out,pins,'normal',obs);qualifier(joint,out/'joint',pins,'joint',obs);verify_evidence(first,out)
if __name__=='__main__':main()
