from pathlib import Path
import hashlib,sys,json,os,subprocess,tarfile,tempfile,tomllib
host,out,fixture=(Path(p).resolve() for p in sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
plan=json.loads((fixture/'binding.json').read_bytes())
def sha(data):return hashlib.sha256(data).hexdigest()
assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()==plan['head']
assert (host/'AGENTS.md').resolve()==host/'CLAUDE.md'
guide=(host/'AGENTS.md').read_text()
command,=[x.split('\n```')[0] for x in guide.split('```sh\n')[1:] if x.startswith('test -f "$worktree/Meta/operator-transfer/mise.toml"')]
assert sha(command.encode())==plan['command']
profile=host/'Meta/operator-transfer/mise.toml'
oldprofile=profile.read_bytes()
assert sha(oldprofile)==plan['profile']
assert tomllib.loads(oldprofile.decode())['tools']['http:trureturing-operator-transfer']['version']==plan['release']['tag'].removeprefix('operator-transfer-v')
other={str(f):sha(f.read_bytes()) for f in (host/'Meta').rglob('mise.toml') if f!=profile}
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
assert pin==plan['tools']
with tempfile.TemporaryDirectory(dir=out) as work:
    folder=Path(work)
    archive=folder/'archive'
    subprocess.run(['curl','--retry','2','-fLsS','-o',archive,'https://github.com/the-omega-institute/trureturing-tools/releases/download/'+pin['version']+'/trureturing-tools.tar.gz'],check=True)
    assert sha(archive.read_bytes())==pin['sha256']
    env={k:v for k,v in os.environ.items() if not k.endswith('TOKEN')}
    env.update(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_DATA_DIR=work+'/mise-data',MISE_STATE_DIR=work+'/mise-state',MISE_CACHE_DIR=work+'/mise-cache',MISE_CONFIG_DIR=work+'/mise-config',LC_ALL='C',worktree=str(host),HOME=work)
    def parity(label):
        target=out/(label+'.json')
        subprocess.run([sys.executable,'-B',fixture/'parity.py',host,target,archive,pin['sha256']],env=env,cwd=work,check=True)
        return json.loads(target.read_bytes())
    selected=parity('selected')
    profile.unlink()
    withdrawn=subprocess.run(['/bin/bash','-c',command],cwd=work,env=env)
    assert withdrawn.returncode!=0
    # Exercise only the two old scripts while the independent component is withdrawn.
    proxy=folder/'nyxid'
    proxy.write_text('#!/bin/sh\nset -eu\n[ "$1 $2 $3 $4 $5" = "ssh exec --principal tester fixture" ]\nexec /bin/sh -c "$6"\n')
    proxy.chmod(0o755)
    timer=folder/'timeout'
    timer.write_text('#!/bin/sh\n[ "$1" = 60 ] || exit 1\nshift\nexec "$@"\n')
    timer.chmod(0o755)
    originalenv=env|dict(PATH=work+':/usr/bin:/bin',OP_SSH_PRINCIPAL='tester',OP_SSH_SERVICE='fixture',OP_TRANSFER_CHUNK='13')
    data=bytes(range(256))
    (folder/'src').write_bytes(data)
    with tarfile.open(archive) as t:
        for mode,src,dst in [('push','src','remote/in'),('pull','remote/in','out')]:
            script=t.extractfile('tools/scripts/agent/openproblem/op-file-'+mode+'.sh').read()
            assert sha(script)==selected['scripts'][mode]
            subprocess.run(['/bin/bash','-c',script.decode(),mode,src,dst],cwd=folder,env=originalenv,check=True)
            assert (folder/dst).read_bytes()==data
    profile.write_bytes(oldprofile)
    restored=parity('restored')
    assert restored==selected
    assert all(sha(Path(f).read_bytes())==s for f,s in other.items())
    assert not subprocess.check_output(['git','-C',host,'diff','--name-only','HEAD'])
    platform='macos-aarch64' if sys.platform=='darwin' else 'linux-aarch64'
    assert selected['binary']==plan['release']['files'][platform]['binary']
    cases=selected['cases'][pin['sha256']]
    assert len(cases)==10
    (out/'verified.json').write_text(json.dumps(dict(head=plan['head'],profile=plan['profile'],source=plan['release']['sha'],platform=platform,binary=selected['binary'],original=selected['scripts'],tools=pin['sha256'],other=len(other),cases=cases,withdrawn=dict(exit=withdrawn.returncode),rollback=sha(data),restored=sha((folder/'out').read_bytes())),indent=2)+'\n')
