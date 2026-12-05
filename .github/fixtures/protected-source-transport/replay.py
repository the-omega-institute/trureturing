from pathlib import Path
import hashlib,json,os,re,subprocess,sys

host=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
cfg=json.loads(os.environ['LEGACY_SEED_REFS'])
state={}
def git(*a):return subprocess.check_output(['git',*a])
def checkout(value):
    git('switch','--detach','--quiet',value)
    assert git('rev-parse','HEAD').decode().strip()==value
def run(name,args):
    proc=subprocess.run(args,capture_output=True)
    (out/(name+'.stdout')).write_bytes(proc.stdout)
    (out/(name+'.stderr')).write_bytes(proc.stderr)
    state[name]=dict(exit=proc.returncode,sha=git('rev-parse','HEAD').decode().strip(),
                     stdout_sha256=hashlib.sha256(proc.stdout).hexdigest(),stderr_sha256=hashlib.sha256(proc.stderr).hexdigest())
    (out/'results.json').write_text(json.dumps(state,indent=2)+'\n')
    return proc
def empty():
    assert not (host/'Meta/tools-release.json').exists() and not (host/'tools').exists()
    assert not list((host/'build/tools-releases').glob('*.tar.gz'))
def groups():
    wf=Path('.github/workflows/ci-current.yml').read_text()
    source=re.search(r'^  source:\n(.*?)(?=^  [a-zA-Z0-9_-]+:\n)',wf,re.M|re.S).group(1)
    start='      - name: Verify the changed generation transport\n        shell: bash\n        run: |\n'
    end='      - name: Cache the tools used by the protected base snapshot\n'
    assert source.count(start)==source.count(end)==1
    raw=source.split(start)[1].split(end)[0].splitlines()
    assert all(line.startswith('          ') for line in raw)
    shell='\n'.join(line[10:] for line in raw)+'\n'
    blocks=re.findall(r'^if .*?^fi\n',shell,re.M|re.S)
    assert len(blocks)==4 and ''.join(blocks)==shell
    return blocks
node=['node','--test','--test-reporter=tap','--test-name-pattern','migration pins the newest complete verified owner','.github/actions/lean-cache-shards/test-generation.mjs']
for name,key,expected in [('cold-original','original',1),('cold-candidate','candidate',0),('pin-rollback','rollback',1),('pin-restored','candidate',0)]:
    checkout(cfg['cold'][key]);empty()
    change=git('diff','--no-renames','--name-only','-z',cfg['refs'][key],'HEAD')
    assert change==b'Meta/tools-release.json\0'
    (out.parent/'changed-paths').write_bytes(change)
    proc=run(name,node)
    assert proc.returncode==expected,(name,proc.stdout[-2500:],proc.stderr[-700:])
    if name=='cold-original': assert b"No module named 'lean_actions_shards'" in proc.stdout
    if name=='pin-rollback': assert b'usage: trureturing-compiler-cache' in proc.stdout
    if expected==0:assert b'# pass 1' in proc.stdout and b'# fail 0' in proc.stdout
    if name=='cold-candidate':
        path=out/'group-1.sh';path.write_text(groups()[0])
        assert 'node --test .github/actions/lean-cache-shards/test-generation.mjs' in path.read_text()
        run('cold-complete-transport-step',['bash','--noprofile','--norc','-ex','-o','pipefail',path])
    empty()
for key in ('original','candidate'):
    checkout(cfg['refs'][key])
    pin=json.loads(Path('Meta/tools-release.json').read_bytes())['sha256']
    installed=run('install-'+key,['python3','.github/scripts/install-tools.py'])
    assert installed.returncode==0 and Path('tools/.release-sha256').read_text().strip()==pin
    with (host/'build/tools-releases'/(pin+'.tar.gz')).open('rb') as stream:
        assert hashlib.file_digest(stream,'sha256').hexdigest()==pin
    proc=run('historical-'+key,node)
    assert proc.returncode==0 and b'# pass 1' in proc.stdout
