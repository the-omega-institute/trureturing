"""Replay the original and paired archives in a clean transport checkout using one reconstructed research repository."""
import hashlib,json,os,platform,shutil,subprocess,sys,tempfile
from pathlib import Path

def sha(b):return hashlib.sha256(b).hexdigest()
def cmd(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env,stderr=subprocess.STDOUT)
def file(p,b,x=False):
    p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(b)
    if x:p.chmod(0o755)
def main():
    host=Path(sys.argv[1]).resolve();assets=Path(sys.argv[2]).resolve();mode=sys.argv[3];out=Path(sys.argv[4]).resolve()
    data=json.loads((assets/'binding.json').read_bytes());assert cmd('git','rev-parse','HEAD',cwd=host).decode().strip()==data[mode]
    profile='Meta/search-sections/mise.toml';pub='http:trureturing-scribe-search-sections'
    assert sha((host/profile).read_bytes())==data['profile_sha256']
    output={};out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as td:
        top=Path(td);repo=top/'research';repo.mkdir()
        if mode=='normal':
            assert (host/'Meta/tools-release.json').is_file()
            for name in ('.github/scripts/install-tools.py','Meta/tools-release.json'):
                file(repo/name,(host/name).read_bytes())
        else:assert not (host/'Meta/tools-release.json').exists()
        for name in data['dossiers']:
            file(repo/'Problems'/name,(assets/'dossiers'/name).read_bytes())
        cmd('git','init','-q','-b','dev',cwd=repo);cmd('git','add','Problems',cwd=repo)
        fixed=os.environ|dict(GIT_AUTHOR_DATE='2026-11-01T12:00:00Z',GIT_COMMITTER_DATE='2026-11-01T12:00:00Z')
        cmd('git','-c','commit.gpgSign=false','-c','user.name=Example','-c','user.email=example@localhost','commit','--no-gpg-sign','-qm','Replay five identified research dossiers',cwd=repo,env=fixed)
        cmd('git','remote','add','origin','https://github.com/the-omega-institute/trureturing.git',cwd=repo)
        cmd('git','update-ref','refs/remotes/origin/dev','HEAD',cwd=repo)
        assert cmd('git','rev-parse','HEAD',cwd=repo).decode().strip()==data['research_git']
        profile_path=repo/profile;live_profile=(host/profile).read_bytes();file(profile_path,live_profile)
        op=repo/'tools/scripts/agent/openproblem';entry=op/'pipeline/gptpro-search.sh'
        bins=top/'bin';bins.mkdir()
        file(bins/'gh',(assets/'gh-fixture').read_bytes(),True);file(bins/'ps',b"#!/bin/sh\nprintf '1 0 init\\n'\n",True)
        file(bins/'sleep',b'#!/bin/sh\ntouch "$OP_SCRATCH/unexpected-wait"\nexit 125\n',True)
        (bins/'python3').symlink_to(sys.executable);mise=shutil.which('mise');assert mise
        if mode=='normal':
            nyx=repo/'tools/scripts/agent/nyx/nyx.py'
            archived_pin=(repo/'Meta/tools-release.json').read_bytes()
        else:assert not entry.exists()
        env=os.environ|dict(PATH=str(bins)+os.pathsep+os.environ['PATH'],MISE_DATA_DIR=str(top/'mise'),MISE_CACHE_DIR=str(top/'cache'),MISE_STATE_DIR=str(top/'state'),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_CEILING_PATHS=str(top),MISE_QUIET='1',NO_COLOR='1',PYTHONDONTWRITEBYTECODE='1',RECORDED_TITLES=str(assets/'titles.json'),OP_LOCK_ROUNDS='1',GIT_CONFIG_COUNT='1',GIT_CONFIG_KEY_0='url.'+str(repo)+'.insteadOf',GIT_CONFIG_VALUE_0='https://github.com/the-omega-institute/trureturing.git')
        sel=(assets/'selection.md').read_bytes();exc=(assets/'exclusions.md').read_bytes()
        arch=('macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64' if platform.machine() in ('aarch64','arm64') else 'linux-x86_64')
        steps=[('selected',data['release']),('rollback',data['previous']),('restored',data['release'])]
        if mode=='normal':steps.insert(0,('historical',None))
        for phase,rel in steps:
            if mode=='normal' and phase in ('historical','selected'):
                if phase=='historical':
                    file(repo/'Meta/tools-release.json',json.dumps(data['historical_aggregate']).encode())
                    profile_path.unlink()
                else:
                    file(nyx,original_carrier);file(repo/'Meta/tools-release.json',archived_pin)
                cmd(sys.executable,'-I','-B',repo/'.github/scripts/install-tools.py','--archive-only',cwd=repo)
                assert sha(entry.read_bytes())==(data['original_operator'] if phase=='historical' else data['aggregate']['entry_sha256'])
                original_carrier=nyx.read_bytes();file(nyx,(assets/'capture-broker.py').read_bytes())
            if rel:
                profile_path.write_bytes((assets/'rollback.toml').read_bytes() if phase=='rollback' else live_profile)
                # Installation uses the real gh in PATH wherever Mise consults it. Only the business call sees recorded gh queries.
                mise_env=env|dict(PATH=os.environ['PATH'])
                cmd(mise,'-C',profile_path.parent,'install',pub,cwd=repo,env=mise_env)
                exe=Path(cmd(mise,'-C',profile_path.parent,'which','--tool',pub,'trureturing-scribe',env=mise_env,cwd=repo).decode().strip())
                assert sha((exe.parent/'StrataLint.Scribe.dll').read_bytes())==rel['platforms'][arch]['assembly_sha256']
            rows={}
            for track,window in [('quick',['2604-2610']),('deep',[])]:
                scratch=top/(phase+'-'+track);s=scratch/'briefs/search-selection-block.md';e=scratch/'briefs/search-exclusions-compact.md';file(s,sel);file(e,exc);capture=scratch/'captured.md'
                var=env|dict(OP_SCRATCH=str(scratch),OP_STATE=str(scratch/'state'),BROKER_INPUT=str(capture),SSHX_HOME=str(scratch/'seats'))
                if mode=='normal':
                    p=subprocess.run(['bash',entry,'recorded',track,*window],cwd=repo,env=var,capture_output=True,timeout=40)
                    assert not (scratch/'unexpected-wait').exists()
                    if phase=='rollback':
                        assert p.returncode==16 and b'PIPELINE_IO_ERROR brief' in p.stderr and not capture.exists(),(p.stdout,p.stderr)
                    else:
                        assert p.returncode==0 and b'NYX_OK' in p.stdout,(p.stdout,p.stderr)
                        assert sha(capture.read_bytes())==data['samples'][track]['delivered_sha256']
                else:
                    p=subprocess.run([mise,'-C',profile_path.parent,'exec',pub,'--','trureturing-scribe','search-sections',s,e],cwd=repo,env=mise_env,capture_output=True,timeout=35)
                    if phase=='rollback':assert p.returncode==2 and not p.stdout
                    else:assert p.returncode==0 and p.stdout==b'\n'+sel+b'\n'+exc+b'\n'
                    assert not entry.exists()
                rows[track]=dict(code=p.returncode,sha256=sha(capture.read_bytes()) if capture.exists() else sha(p.stdout))
            output[phase]=dict(cases=rows,assembly=sha((exe.parent/'StrataLint.Scribe.dll').read_bytes()) if rel else None)
        assert profile_path.read_bytes()==live_profile
        (out/'result.json').write_text(json.dumps(dict(mode=mode,revision=data[mode],platform=arch,profile_sha256=data['profile_sha256'],results=output),indent=2)+'\n')
if __name__=='__main__':main()
