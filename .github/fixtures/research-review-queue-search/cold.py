"""Run the issued operator on frozen research inputs and compare the actual Nyx request."""
import hashlib,json,os,platform,subprocess,sys,tempfile
from pathlib import Path

def put(path,data,executable=False):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data.encode() if isinstance(data,str) else data)
    if executable:path.chmod(0o755)
def sha(data):return hashlib.sha256(data).hexdigest()
def run(*args,**opts):return subprocess.check_output(list(map(str,args)),**opts)
def load(p):return json.loads(p.read_bytes())
PROFILE='Meta/research-search-operator/mise.toml'
ENTRY='tools/scripts/agent/openproblem/pipeline/gptpro-search.sh'
TOOL='http:trureturing-research-search'
def main():
    host,assets,mode,out=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),sys.argv[3],Path(sys.argv[4]).resolve()
    bind=load(assets/'binding.json');revision=run('git','rev-parse','HEAD',cwd=host).decode().strip()
    assert revision==bind[mode]
    assert not (host/ENTRY).exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    assert sha((host/PROFILE).read_bytes())==bind['profile_sha256']
    records={};out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        top=Path(tmp).resolve();repo=top/'research';outside=top/'external working directory';repo.mkdir();outside.mkdir()
        for p in (assets/'dossiers').glob('*.md'):put(repo/'Problems'/p.name,p.read_bytes())
        run('git','init','-q','-b','dev',cwd=repo);run('git','add','Problems',cwd=repo)
        dates=dict(GIT_AUTHOR_DATE='2026-11-01T12:00:00Z',GIT_COMMITTER_DATE='2026-11-01T12:00:00Z')
        run('git','-c','commit.gpgSign=false','-c','user.name=Example','-c','user.email=example@localhost','commit','--no-gpg-sign','-qm','Replay five identified research dossiers',cwd=repo,env=os.environ|dates)
        run('git','remote','add','origin','https://github.com/the-omega-institute/trureturing.git',cwd=repo);run('git','update-ref','refs/remotes/origin/dev','HEAD',cwd=repo)
        assert run('git','rev-parse','HEAD',cwd=repo).decode().strip()==bind['fixture']
        for filename,digest in bind['dependencies'].items():
            raw=(host/filename).read_bytes();assert sha(raw)==digest;put(repo/filename,raw)
        bins=top/'bin';put(bins/'gh',(assets/'gh-fixture').read_bytes(),True);put(bins/'ps',"#!/bin/sh\necho '1 0 init'\n",True)
        put(bins/'sleep','#!/bin/sh\ntest "$1" = 600 && test ! -d "$OP_STATE/gptpro.lock" && echo "$1" >> "$OP_SCRATCH/waits"\n',True)
        carrier=top/'carrier';put(carrier,(assets/'carrier').read_bytes(),True)
        env=os.environ|dict(MISE_DATA_DIR=str(top/'mise'),MISE_CACHE_DIR=str(top/'cache'),MISE_STATE_DIR=str(top/'state'),MISE_CEILING_PATHS=str(top),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_QUIET='1',MISE_YES='1',NO_COLOR='1',RECORDED_TITLES=str(assets/'titles.json'),PYTHONDONTWRITEBYTECODE='1',OP_LOCK_ROUNDS='1',GIT_CONFIG_COUNT='1',GIT_CONFIG_KEY_0='url.'+str(repo)+'.insteadOf',GIT_CONFIG_VALUE_0='https://github.com/the-omega-institute/trureturing.git',NYX_CLI=str(carrier),NYX_RECONNECT_ATTEMPTS='0')
        for d,t in [(repo,'trureturing-search-brief'),(repo/'Meta/search-sections','trureturing-scribe-search-sections')]:
            run('mise','-C',d,'install','http:'+t,cwd=outside,env=env)
        profile=repo/PROFILE;entry=repo/ENTRY;lock=repo/'Meta/tools-release.json';config=(host/PROFILE).read_bytes()
        if mode=='normal':put(repo/'.github/scripts/install-tools.py',(host/'.github/scripts/install-tools.py').read_bytes())
        phases=['selected','rollback','restored'];phases=(['historical'] if mode=='normal' else [])+phases
        for phase in phases:
            if mode=='normal' and phase in ('historical','selected'):
                pin=bind['historical_aggregate'] if phase=='historical' else load(host/'Meta/tools-release.json')
                put(lock,json.dumps(pin).encode())
                run(sys.executable,'-I','-B',repo/'.github/scripts/install-tools.py','--archive-only',cwd=repo)
                assert sha(entry.read_bytes())==(bind['original_operator'] if phase=='historical' else bind['aggregate']['entry_sha256'])
            if phase!='historical':
                put(profile,(assets/'rollback.toml').read_bytes() if phase=='rollback' else config)
                run('mise','-q','-C',profile.parent,'install',TOOL,cwd=outside,env=env)
                root=Path(run('mise','-C',profile.parent,'where',TOOL,cwd=outside,env=env).decode().strip())
                exe=root/'trureturing-research-search'
                if phase=='rollback':assert not exe.exists() and (root/'trureturing-seat-attempt').is_file()
                else:
                    arch='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64' if platform.machine() in ('arm64','aarch64') else 'linux-x86_64'
                    assert sha(exe.read_bytes())==bind['release']['platforms'][arch]['binary']
            cases={}
            for key,track in [('quick','quick'),('deep','deep'),('eof-quota','deep'),('partial','quick')]:
                scratch=top/(phase+'-'+key);transport=scratch/'transport'
                for name in ('listing.json','stream.sse'):put(transport/name,(assets/name).read_bytes())
                for name,src in [('search-selection-block.md','selection.md'),('search-exclusions-compact.md','exclusions.md')]:put(scratch/'briefs'/name,(assets/src).read_bytes())
                if key in ('eof-quota','partial'):
                    put(transport/'chat.1.rc','1');put(transport/'stream.1.sse','' if key=='eof-quota' else 'data: retained partial\n\n');put(transport/'chat.1.stderr','unexpected EOF during chunk size line\n')
                if key=='eof-quota':
                    put(transport/'chat.2.rc','1');put(transport/'stream.2.sse','');put(transport/'chat.2.stderr','oracle_quota_exceeded\n')
                var=env|dict(OP_STATE=str(scratch/'state'),OP_SCRATCH=str(scratch),FAKE_DIR=str(transport),PATH=str(bins)+':'+env['PATH'])
                args=['recorded',track]+(['2604-2610'] if track=='quick' else [])
                if mode=='normal':command=['bash',entry,*args]
                else:
                    # Invoke the public version selected by this profile while retaining the caller's cwd.
                    command=[exe,'--repo',repo,*args]
                if mode=='joint' and phase=='rollback':
                    try:subprocess.run(command,cwd=outside,env=var,check=True)
                    except FileNotFoundError:p=None
                    else:raise AssertionError('withdrawn command still available')
                    code=127
                else:
                    p=subprocess.run(command,cwd=outside,env=var,capture_output=True,timeout=100)
                    code=p.returncode
                seen=transport/'request.seen';outpath=scratch/'results/gptpro-search-recorded.out'
                if phase=='rollback':
                    assert code==(12 if mode=='normal' else 127) and not seen.exists() and not outpath.exists(),(code,p)
                    cases[key]=dict(code=code,sent=False);continue
                assert code==(1 if key=='partial' else 0),(phase,key,code,p.stdout,p.stderr,(scratch/'logs/gptpro-search-recorded.log').read_text() if (scratch/'logs/gptpro-search-recorded.log').exists() else '')
                content=load(seen)['messages'][0]['content'].encode();brief=(scratch/'briefs/gptpro-search-recorded.md').read_bytes()
                assert content==brief and sha(content)==bind['samples'][track]['sha256']
                calls=[json.loads(line) for line in (transport/'calls.jsonl').read_text().splitlines()]
                assert len(calls)==(6 if key=='eof-quota' else 2),calls
                assert all(Path(c['cwd']).resolve()==outpath.parent for c in calls),calls
                if key=='partial':
                    assert b'NYX_FAIL' in p.stdout and Path(str(outpath)+'.stream').read_bytes()==b'data: retained partial\n\n'
                else:
                    assert b'NYX_OK' in p.stdout and outpath.read_text()=='Hello, world.' and load(Path(str(outpath)+'.status.json'))['status']=='COMPLETE'
                if key=='eof-quota':
                    assert (scratch/'waits').read_text().splitlines()==['600']
                    for suffix in ('try1','quota1'):
                        assert (scratch/'results/failed'/('gptpro-search-recorded.out.stderr.'+suffix)).is_file()
                assert not (scratch/'state/gptpro.lock').exists()
                cases[key]=dict(code=code,bytes=len(content),sha256=sha(content),calls=len(calls),sent=True)
            records[phase]=cases
        assert records['selected']==records['restored']
        if mode=='normal':assert records['historical']==records['selected']
        else:assert not lock.exists() and not entry.exists()
        assert profile.read_bytes()==config and all(sha((repo/f).read_bytes())==v for f,v in bind['dependencies'].items())
    (out/'result.json').write_text(json.dumps(dict(revision=revision,profile_sha256=bind['profile_sha256'],records=records),indent=2)+'\n')
if __name__=='__main__':main()
