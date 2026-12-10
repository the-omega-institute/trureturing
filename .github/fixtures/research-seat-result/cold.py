from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile
from replay import compare
from select_result import entry
from host_projection import PROFILE,TOOL
def digest(data):return hashlib.sha256(data).hexdigest()
def run(*args,**kw):return subprocess.check_output(list(map(str,args)),**kw)
def put(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data)
def main():
    host,assets=map(lambda x:Path(x).resolve(),sys.argv[1:3]);mode=sys.argv[3];out=Path(sys.argv[4]).resolve()
    bind=json.loads((assets/'binding.json').read_bytes())
    assert run('git','rev-parse','HEAD',cwd=host).decode().strip()==bind[mode]
    config=(host/PROFILE).read_bytes()
    assert digest(config)==bind['profile_sha256']
    old=(assets/'rollback.toml').read_bytes()
    results={}
    with tempfile.TemporaryDirectory() as tmp:
        top=Path(tmp).resolve();repo=top/'host';repo.mkdir()
        run('git','init','-q',repo)
        env=dict(MISE_DATA_DIR=str(top/'mise'),MISE_CACHE_DIR=str(top/'cache'),MISE_STATE_DIR=str(top/'state'),MISE_CEILING_PATHS=str(top),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_QUIET='1',NO_COLOR='1')
        profile=repo/PROFILE
        installer='.github/scripts/install-tools.py';lock='Meta/tools-release.json'
        phases=['selected','rollback','restored']
        if mode=='normal':
            put(repo/installer,(host/installer).read_bytes())
            assert not (host/entry).exists()
            phases.insert(0,'historical')
        else:
            assert not (host/lock).exists() and not (host/entry).exists()
        for phase in phases:
            if mode=='normal' and phase in ('historical','selected'):
                put(repo/lock,json.dumps(bind['historical_aggregate']).encode() if phase=='historical' else (host/lock).read_bytes())
                run(sys.executable,'-I','-B',repo/installer,'--archive-only',cwd=repo)
                assert digest((repo/entry).read_bytes())==(bind['original_operator'] if phase=='historical' else bind['aggregate']['entry_sha256'])
            if phase!='historical' or bind['historical_profile']:
                put(profile,old if phase in ('historical','rollback') else config)
                run('mise','-C',profile.parent,'install',TOOL,cwd=repo,env=os.environ|env)
            direct=['mise','-C',str(profile.parent),'exec',TOOL,'--','trureturing-seat-attempt','--latest-result'] if mode=='joint' else None
            cases=compare(repo,env,phase=='rollback',direct)['cases']
            if mode=='normal' and phase!='rollback':assert cases==bind['baseline']
            if mode=='joint':assert not (repo/entry).exists() and not (repo/lock).exists()
            results[phase]=cases
        assert profile.read_bytes()==config
    out.mkdir(parents=True,exist_ok=True)
    (out/'result.json').write_text(json.dumps(dict(revision=bind[mode],profile_sha256=digest(config),results=results),indent=2)+'\n')
if __name__=='__main__':main()
