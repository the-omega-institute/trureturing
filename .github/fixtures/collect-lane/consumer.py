"""Compare the public collector and archived shell on a completed research attempt and its landed host branch."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import io
import json
import os
import subprocess
import sys
import tarfile

host, output, fixture = (Path(s).resolve() for s in sys.argv[1:])
binding=json.loads((fixture/'binding.json').read_bytes())
guide=(host/'CLAUDE.md').read_text()
line,=[l for l in guide.splitlines() if l.startswith('mise --quiet -C Meta/research-deposit') and '--collect-lane' in l]
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
runtime='http:trureturing-research-deposit'
profile=host/'Meta/research-deposit/mise.toml'
assert sha256(profile.read_bytes()).hexdigest()==binding['profile']
def gh(route,raw=False):
    cmd=['gh','api','--allow-escape-sequences']
    if raw:cmd+=['-H','Accept: application/octet-stream']
    return subprocess.check_output(cmd+[route])
tools='repos/the-omega-institute/trureturing-tools/releases/'
release=json.loads(gh(tools+'tags/'+pin['version']))
asset,=[x for x in release['assets'] if x['name']=='trureturing-tools.tar.gz']
archive=gh(tools+'assets/'+str(asset['id']),True)
assert sha256(archive).hexdigest()==pin['sha256']==asset['digest'].removeprefix('sha256:')
with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tar:
    old=tar.extractfile('tools/scripts/agent/collect_lane.sh').read()
assert sha256(old).hexdigest()==binding['original']
def call(*cmd,cwd=None,env=None):return subprocess.check_output(cmd,cwd=cwd,env=env,text=True).strip()
assert call('git','-C',host,'rev-parse','HEAD')==binding['head']
with TemporaryDirectory() as tmp:
    temp=Path(tmp);worktree=temp/'research workspace';worktree.mkdir()
    cli=temp/'collect.sh';cli.write_bytes(old)
    env=os.environ|{'TMPDIR':str(temp),'MISE_TRUSTED_CONFIG_PATHS':str(host)}
    config=temp/'gh';config.mkdir(mode=0o700)
    token=env.get('GH_TOKEN') or env.get('GITHUB_TOKEN')
    assert token
    account=config/'hosts.yml'
    account.write_text('github.com:\n    oauth_token: '+token+'\n    git_protocol: https\n')
    account.chmod(0o600);env['GH_CONFIG_DIR']=str(config)
    subprocess.run(['mise','-C',profile.parent,'install',runtime],env=env,check=True)
    issued=call('mise','-C',profile.parent,'which','trureturing-research-deposit','--tool',runtime,env=env)
    assert Path(issued).is_file()
    flight=binding['flight'];branch=binding['branch'];head=binding['worktree_head']
    attempt=temp/'consensus-rnd/sshx'/flight/'attempt-1';attempt.mkdir(parents=True)
    for name in ('status.json','result.json','completion.sentinel'):
        (attempt/name).write_bytes((fixture/name).read_bytes())
    def git(*args):return call('git','-C',worktree,*args)
    git('init','--quiet');git('remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    git('sparse-checkout','set','--no-cone','/README.md')
    git('fetch','--quiet','--depth=2','--no-tags','--filter=blob:none','origin',head)
    git('checkout','--quiet','-b',branch,head)
    git('update-ref','refs/remotes/origin/dev',git('rev-parse',head+'^'))
    def get(prefix,args):
        if prefix==selected and len(args)==3:
            variables=env|dict(flight=args[0],worktree=args[1],attempt=args[2])
            return subprocess.run(['bash','-c',line],env=variables,cwd=host,capture_output=True,text=True)
        return subprocess.run(prefix+args,env=env,cwd=temp,capture_output=True,text=True)
    # The documented guide selects the runtime from the operator's ordinary host.
    # The inspected worktree may be in another directory or contain an older checkout.
    selected=['mise','--quiet','-C',str(profile.parent),'exec',runtime,'--','trureturing-research-deposit','--collect-lane']
    results={}
    def compare(name,args,code,markers):
        historical=get(['bash',str(cli)],args)
        actual=get(selected,args)
        assert (actual.returncode,actual.stdout,actual.stderr)==(historical.returncode,historical.stdout,historical.stderr),(name,actual,historical)
        assert actual.returncode==code and all(v in actual.stdout+actual.stderr for v in markers),(name,actual)
        results[name]={'exit':code,'report':actual.stdout,'errors':actual.stderr}
        return actual
    compare('usage',[],64,['COLLECT_USAGE'])
    compare('missing-status',[flight,str(worktree),'2'],65,['COLLECT_NO_STATUS'])
    compare('wrong-worktree',[flight,str(attempt)],66,['COLLECT_BAD_WORKTREE'])
    args=[flight,str(worktree),'1']
    old_state=(git('rev-parse','HEAD'),git('status','--porcelain'))
    outcome=compare('complete',args,0,['sentinel=present','=== envelope\n','=== merge-tree\nclean','42232 MERGED','COLLECT_OK'])
    backup=(attempt/'result.json').read_bytes();(attempt/'result.json').unlink()
    compare('missing-envelope',args,0,['=== envelope ABSENT','COLLECT_OK'])
    (attempt/'result.json').write_bytes(backup)
    assert old_state==(git('rev-parse','HEAD'),git('status','--porcelain'))
    previous=profile.read_bytes();old_profile=(fixture/'previous-profile.toml').read_bytes()
    profile.write_bytes(old_profile)
    try:
        rejected=get(selected,args)
        assert 'COLLECT_OK' not in rejected.stdout and rejected.returncode!=0
        recovered=get(['bash',str(cli)],args)
        assert (recovered.returncode,recovered.stdout)==(0,outcome.stdout)
    finally:profile.write_bytes(previous)
    restored=get(selected,args);assert (restored.returncode,restored.stdout)==(0,outcome.stdout)
    # Two isolated local continuations of the real inspected branch provide a conflict.
    original=git('rev-parse','HEAD')
    def side(text):
        blob=subprocess.check_output(['git','-C',worktree,'hash-object','-w','--stdin'],input=text.encode()).decode().strip()
        index_env=os.environ|{'GIT_INDEX_FILE':str(temp/('conflict-'+text+'.index'))}
        subprocess.run(['git','-C',worktree,'read-tree',original],env=index_env,check=True)
        subprocess.run(['git','-C',worktree,'update-index','--add','--cacheinfo','100644,'+blob+',collect-report-test'],env=index_env,check=True)
        tree=call('git','-C',worktree,'write-tree',env=index_env)
        return call('git','-C',worktree,'-c','user.name=Research fixture','-c','user.email=fixture@example.invalid','commit-tree',tree,'-p',original,'-m',text)
    tip=side('branch');base=side('dev')
    git('update-ref','refs/heads/'+branch,tip);git('update-ref','refs/remotes/origin/dev',base)
    compare('conflict',args,0,['=== merge-tree\nCONFLICT','42232 MERGED','COLLECT_OK'])
    output.write_text(json.dumps({'head':binding['head'],'source':binding['release']['source'],'flight':flight,'host_pr':42232,'rows':results,'withdrawn':rejected.returncode,'restored':True},indent=2)+'\n')

