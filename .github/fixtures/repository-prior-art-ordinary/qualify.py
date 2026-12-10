from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,re,shutil,subprocess,sys
from replay import exercise,suite

host,controls,out=[Path(x).resolve() for x in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
d=json.loads((controls/'binding.json').read_bytes())
def sha(data):return sha256(data).hexdigest()
def text(*cmd,**kw):return subprocess.check_output(cmd,text=True,**kw).strip()
def git(folder,*args):return text('git','-C',folder,*args)
assert git(host,'rev-parse','HEAD')==d['head'] and not (host/'tools').exists()
active=host/'Meta/repository-prior-art/mise.toml';previous=host/'Meta/oeis-prior-art/mise.toml'
assert sha(active.read_bytes())==d['profile'] and sha(previous.read_bytes())==d['previous_profile']
guide=(host/'skills/autonomous-research/SKILL.md').read_text()
cmd,=re.findall(r'`(mise -C Meta/repository-prior-art [^`]+)`',guide)
assert cmd==d['command']+' TERM [TERM ...]'
refs=d['cases']['refs'];path='tools/scripts/agent/prior-art.sh'
with TemporaryDirectory() as temp:
    tmp=Path(temp);objects=tmp/'objects.git'
    git(tmp,'init','--bare','-q',str(objects))
    git(objects,'remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    git(objects,'fetch','-q','--no-tags','--depth=1','origin',*sorted(set(refs.values())))
    old=tmp/'historical.sh';old.write_bytes(subprocess.check_output(['git','-C',objects,'show',d['historical']+':'+path]))
    current=tmp/'installed.sh'
    current.write_bytes(subprocess.check_output(['gh','api','--allow-escape-sequences','-H','Accept: application/vnd.github.raw+json',
                      'repos/the-omega-institute/trureturing-tools/contents/'+path+'?ref='+d['aggregate_source']]))
    assert sha(current.read_bytes())==d['legacy']
    ci_env=dict(os.environ,MISE_DATA_DIR=str(tmp/'data'),MISE_CACHE_DIR=str(tmp/'cache'),MISE_STATE_DIR=str(tmp/'state'),
                MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    mise=shutil.which('mise');assert mise
    prefix=[mise,'-C',str(active.parent)];tool='http:trureturing-repository-prior-art';program='trureturing-prereg-readings'
    def install():
        subprocess.run([*prefix,'install',tool],cwd=host,env=ci_env,check=True)
        exe=Path(text(*prefix,'which','--tool',tool,program,cwd=host,env=ci_env));return sha(exe.read_bytes())
    selected=install();assert selected in d['release']['binaries'].values()
    native=[*prefix,'exec',tool,'--','/usr/bin/env','-C','{checkout}',program,'repository-prior-art']
    def run_layouts(stage):
        rows={}
        for label,cases in suite().items():
            rows[label]=exercise(objects/'objects',refs,old if label=='historical' else current,native,label,
                                 d['cases']['issue'],cases,out/stage/label,credential_env=ci_env)
        return rows
    states={'clean':run_layouts('clean')}
    # Use the guide on the actual installed host. Freeze the open-PR result once across both readers.
    toolpath=tmp/'replay-gh';toolpath.mkdir()
    result=subprocess.run(['gh','pr','list','--repo','the-omega-institute/trureturing','--state','open','--search','Foata','--limit','10','--json','number,title','-q','.[]|"#\\(.number) \\(.title)"'],capture_output=True,check=True)
    (out/'current-open-pr.txt').write_bytes(result.stdout)
    shim=toolpath/'gh';shim.write_text('#!/bin/sh\ncat "$CURRENT_PR_RESPONSE"\n');shim.chmod(0o755)
    env=ci_env|{'PATH':str(toolpath)+os.pathsep+ci_env['PATH'],'CURRENT_PR_RESPONSE':str(out/'current-open-pr.txt'),'PRIOR_ART_BASE':'HEAD'}
    def actual(p):
        run=subprocess.run([*p,'Foata'],cwd=host,env=env,capture_output=True);assert run.returncode==3 and b'PRIOR_ART_RESULT outcome=hits surfaces=' in run.stdout
        return run.stdout
    actual_command=[v.replace('{checkout}',str(host)) for v in native]
    before=actual(['bash',str(current)]);assert before==actual(actual_command)
    (out/'normal-before.stdout').write_bytes(before)
    config=active.read_bytes()
    active.write_text(previous.read_text().replace('http:trureturing-external-prior-art',tool))
    rollback=install();assert rollback!=selected
    refused=subprocess.run([*actual_command,'Foata'],cwd=host,env=env,capture_output=True)
    assert refused.returncode==2 and b'first argument must look like A123456' in refused.stderr
    (out/'component-rollback.stderr').write_bytes(refused.stderr)
    active.write_bytes(config);assert install()==selected
    after=actual(actual_command);assert after==before
    (out/'normal-restored.stdout').write_bytes(after)
    states['restored']=run_layouts('restored')
    assert states['clean']==states['restored']==d['cases']['rows'] and not git(host,'status','--porcelain')
    report=dict(head=d['head'],profile=d['profile'],source=d['release']['source'],current=selected,states=states,
        ordinary=dict(before=sha(before),after=sha(after),exit=3),rollback=dict(exit=2,stderr=sha(refused.stderr),binary=rollback))
    (out/'accepted.json').write_text(json.dumps(report,indent=2)+'\n')
