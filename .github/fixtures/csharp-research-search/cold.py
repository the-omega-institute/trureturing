"""Compare the two installed guide commands at the frozen host and aggregate-free candidate."""
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

def sha(data):return hashlib.sha256(data).hexdigest()
def run(*args,**kwargs):return subprocess.check_output(list(map(str,args)),**kwargs)
def load(path):return json.loads(path.read_bytes())
def documented(text, args):
    prefix,=re.findall(r"`(mise exec [^\n`]*?) "+re.escape(args)+r"`",text)
    return prefix.split()

def qualify(host, assets, mode, out):
    bind=load(assets/'binding.json')
    profile='.config/mise/conf.d/search-brief.toml'
    actual=run('git','rev-parse','HEAD',cwd=host).decode().strip()
    assert actual==bind[mode]
    assert (host/'Meta/tools-release.json').exists()==(mode=='normal')
    old=(assets/'rollback.toml').read_bytes();selected=(host/profile).read_bytes()
    assert sha(selected)==bind['profile_sha256']
    tools=['http:trureturing-search-brief','http:trureturing-scribe-search-brief']
    data0=tomllib.loads(old.decode())['tools']; data1=tomllib.loads(selected.decode())['tools']
    assert data1[tools[1]]==data0[tools[1]]
    args='SEAT_ID OUT [deep|quick] [WINDOW]'
    pos=documented((host/'CLAUDE.md').read_text(),args)
    cod=documented((host/'CLAUDE.md').read_text(),'LETTER ROUND [deep|quick] [WINDOW]')
    assert pos==documented((host/'skills/autonomous-research/SKILL.md').read_text(),args)
    assert pos==['mise','exec',tools[0],'--','trureturing-search-brief']
    assert cod==['mise','exec',*tools,'--','trureturing-scribe','codex-search']
    out.mkdir(parents=True,exist_ok=True)
    records={};programs={}
    original=run('git','remote','get-url','origin',cwd=host).decode().strip()
    with tempfile.TemporaryDirectory() as name:
        tmp=Path(name).resolve(); frozen=tmp/'frozen.git'
        run('git','init','--bare','--quiet',frozen)
        dev=bind['base']
        run('git','-C',frozen,'fetch','--quiet','--no-tags','--depth=1','https://github.com/the-omega-institute/trureturing.git',dev+':refs/heads/dev')
        run('git','fetch','--quiet','--no-tags','--depth=1',frozen,dev+':refs/remotes/origin/dev',cwd=host)
        assert run('git','rev-parse','origin/dev',cwd=host).decode().strip()==dev
        git=shutil.which('git');assert git
        shims=tmp/'bin';shims.mkdir()
        gh=shims/'gh'
        gh.write_text('#!'+sys.executable+'\n'+"""import os,sys,json
from pathlib import Path
a=sys.argv[1:]
assert a[:5]==['issue','list','--state','open','--search'] and a[6:11]==['--limit','500','--json','number,title','--jq'] and len(a)==12
q=a[5].split()[0];assert q in ('Preregister','preregistration') and a[5]==q+' in:title'
if q=='preregistration' and os.environ.get('FAIL_SECOND'):
 print('recorded issue query failure',file=sys.stderr);sys.exit(7)
for row in json.loads((Path(os.environ['CAPTURE'])/(q+'.json')).read_bytes()):print('#'+str(row['number'])+' '+row['title'])
"""); gh.chmod(0o755)
        session=tmp/'scratch';briefs=session/'briefs';briefs.mkdir(parents=True)
        exc=session/'exclusions';exc.write_text('Already assessed — 🦉\n')
        outpos=briefs/'position.md';outcod=briefs/'codex-search-A-r1.md'
        env=os.environ|dict(GIT_CONFIG_COUNT='1',GIT_CONFIG_KEY_0='url.'+str(frozen)+'.insteadOf',GIT_CONFIG_VALUE_0=original,
             MISE_DATA_DIR=str(tmp/'data'),MISE_CACHE_DIR=str(tmp/'cache'),MISE_STATE_DIR=str(tmp/'state'),MISE_QUIET='1',
             MISE_CEILING_PATHS=str(host.parent),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_ACTIVATE_AGGRESSIVE='1',
             PATH=str(shims)+os.pathsep+os.environ['PATH'],CAPTURE=str(assets),OP_SCRATCH=str(session),OP_SEARCH_WORKTREE='research worktree',
             OP_SEARCH_OUTPUT_DIR='session results',OP_CODEX_EXCLUSIONS=str(exc),OP_NAME_PREFIX='host-')
        try:
            for phase,config in [('historical',old),('selected',selected),('rollback',old),('restored',selected)]:
                (host/profile).write_bytes(config)
                run('mise','install',*tools,env=env,cwd=host)
                pins={}
                for tool,exe in zip(tools,['trureturing-search-brief','trureturing-scribe']):
                    dest=Path(run('mise','where',tool,cwd=host,env=env).decode().strip())
                    paths=[p for p in dest.rglob(exe) if p.is_file()];entry,=paths
                    dll=entry.parent/'StrataLint.Scribe.dll'
                    pins[tool]=dict(entry=sha(entry.read_bytes()),dll=sha(dll.read_bytes()) if dll.is_file() else None)
                programs[phase]=pins
                cases=[('pos-deep',pos,['research',str(outpos),'deep'],outpos,{},0),
                       ('pos-quick',pos,['nyxid-oracle:research',str(outpos),'quick','2611-2612'],outpos,{},0),
                       ('pos-invalid',pos,['A',str(outpos),'quick','2600'],outpos,{},1),
                       ('cod-deep',cod,['A','1','deep'],outcod,{},0),
                       ('cod-quick',cod,['A','1','quick','2611-2612'],outcod,{},0),
                       ('cod-missing',cod,['A','1','deep'],outcod,{'OP_CODEX_EXCLUSIONS':''},11),
                       ('cod-invalid',cod,['A','1','unsafe'],outcod,{},13),
                       ('cod-failed',cod,['A','1','quick','2611'],outcod,{'FAIL_SECOND':'1'},16)]
                result={}
                for key,cmd,argv,p,extra,expected in cases:
                    before=b'previous output\n';p.write_bytes(before)
                    child=subprocess.run(cmd+argv,env=env|extra,cwd=host,capture_output=True,timeout=120)
                    output=p.read_bytes()
                    assert child.returncode==expected and (output==before if expected else len(output)>1000),(phase,key,child.returncode,child.stderr[-1400:])
                    result[key]={'exit':expected,'output':sha(output),'bytes':len(output),'stdout':sha(child.stdout),'stderr':sha(child.stderr)}
                records[phase]=result
        finally:
            (host/profile).write_bytes(selected)
    assert all(cases==records['historical'] for cases in records.values())
    assert programs['historical']==programs['rollback'] and programs['selected']==programs['restored']
    assert programs['selected'][tools[0]]!=programs['historical'][tools[0]] and programs['selected'][tools[0]]['dll']
    assert programs['selected'][tools[1]]==programs['historical'][tools[1]] and programs['selected'][tools[1]]['dll']
    queries={q:sha((assets/(q+'.json')).read_bytes()) for q in ('Preregister','preregistration')}
    assert queries==bind['queries']
    (out/'result.json').write_text(json.dumps(dict(revision=actual,mode=mode,system=platform.system(),arch=platform.machine(),
          queries=queries,records=records,programs=programs,profile_sha256=sha(selected),dev=dev),indent=2)+'\n')
if __name__=='__main__':
    host,assets=map(lambda p:Path(p).resolve(),sys.argv[1:3])
    qualify(host,assets,sys.argv[3],Path(sys.argv[4]).resolve())
