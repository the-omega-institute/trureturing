from hashlib import sha256
from pathlib import Path
import json, os, platform, runpy, sys, subprocess, tempfile
area=Path(__file__).resolve().parent
execute=runpy.run_path(str(area/'exercise.py'))['execute']
host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
binding=json.loads((area/'binding.json').read_bytes())
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
assert all(pin[k]==binding['pin'][k] for k in ('version','source_sha','sha256','previous_pin'))
repo='the-omega-institute/trureturing-tools'
def git(*args):return subprocess.check_output(['git','-C',host,*args],text=True).strip()
assert git('rev-parse','HEAD')==binding['head']
config=host/'Meta/landing-pr'
mac=platform.system()=='Darwin'
assert platform.machine().lower() in ('arm64','aarch64')
cfg=config if mac else config/'source'
tool='http:chrono-pr' if mac else 'cargo:chrono-harness/chrono-harness-pr'
with tempfile.TemporaryDirectory(dir=out.parent) as scratch:
    temp=Path(scratch).resolve();archive=temp/'trureturing-tools.tar.gz'
    with archive.open('wb') as stream:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
                        f"repos/{repo}/releases/assets/{binding['pin']['asset']}"],stdout=stream,check=True)
    assert sha256(archive.read_bytes()).hexdigest()==pin['sha256']
    env=os.environ.copy();env.update(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_YES='1')
    subprocess.run(['mise','--quiet','-C',cfg,'install',tool],env=env,check=True)
    business=execute(host,archive,out)
    profile=cfg/'mise.toml';current=profile.read_text();old=binding['old_release']
    if mac:
        prev=current.replace(binding['source'],old['source']).replace(binding['tag'].removeprefix('v'),'0.1.31')
        for fn,digest in binding['digests'].items():
            if fn in old['assets']:prev=prev.replace(digest,old['assets'][fn])
    else:
        prev=current.replace(binding['source'],old['source'])
    assert prev!=current and old['source'] in prev
    def control(name):
        result=subprocess.run(['mise','--quiet','-C',cfg,'exec',tool,'--','chrono-pr','pr-merge-watch','--host-root',host,'--repository','the-omega-institute/trureturing','--pr','39174'],env=env,capture_output=True,input=b'')
        (out/(name+'.stdout')).write_bytes(result.stdout);(out/(name+'.stderr')).write_bytes(result.stderr)
        return dict(exit=result.returncode,stdout_sha256=sha256(result.stdout).hexdigest(),stderr_sha256=sha256(result.stderr).hexdigest()),result.stdout+result.stderr
    try:
        profile.write_text(prev)
        subprocess.run(['mise','--quiet','-C',cfg,'install',tool],env=env,check=True)
        rollback,output=control('rollback')
        previous_result=json.loads(output)
        assert rollback['exit']==previous_result['command_exit_code']==2 and previous_result['command']=='pr-merge-watch' and previous_result['error']=='unknown command; use --help'
    finally:
        profile.write_text(current)
    restored,output=control('restored')
    record=json.loads(output)
    assert restored['exit']==record['command_exit_code']==0 and record['outcome']=='passed' and record['pr_state']=='MERGED'
    assert record['pr']==39174 and record['merge_commit']=='1f8b5b7da392b04f4d225aff9e36984268a3aac2'
    assert json.loads((host/'Meta/tools-release.json').read_bytes())==pin
    assert not git('status','--porcelain','--untracked-files=no')
    (out/'result.json').write_text(json.dumps(dict(host=binding['head'],source=binding['source'],platform=platform.platform(),rollback=rollback,restored=restored,business=business),indent=2)+'\n')
