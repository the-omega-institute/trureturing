"""Recreate the selected overlay and the commit object identified by the measuring runner."""
from pathlib import Path
import json
import subprocess

def run(*args,cwd,env,data=None):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env,input=data)

def project_tree(host,seed,area,project,chrono,identity,plan,env):
    head=identity['historical_head']
    selected=identity['candidate_sha']
    base=identity['historical_base']
    def execute(*args):
        return run(*args,cwd=host,env=env)
    for name in ('Meta/FILEMAP.toml','lean-report-inputs.json'):
        value=(seed/name).read_bytes()
        (area/Path(name).name).write_bytes(value)
        (host/name).write_bytes(value)
    (area/'plan.json').write_text(json.dumps(dict(plan,base=base))+'\n')
    (area/'producer-paths').write_bytes(execute(project,seed,selected,host,head))
    (host/'Meta/FILEMAP.toml').write_bytes(execute(project,'paired-filemap',seed,selected,host,head))
    (host/'Meta/tools-release.json').unlink()
    execute(project,'bind-comparison',seed,selected,host,head,area,chrono,identity['controller_sha'],'ordinary')
    return json.loads((area/'comparison.json').read_bytes())

def restore_pair(host,area,original,rebuilt,commit,plan,env):
    assert {k:v for k,v in rebuilt.items() if k!='paired_base'}=={k:v for k,v in original.items() if k!='paired_base'}
    oid=original['paired_base']
    assert run('git','hash-object','-w','-t','commit','--stdin',cwd=host,env=env,data=commit).decode().strip()==oid
    def rev(value):
        return run('git','rev-parse',value,cwd=host,env=env).strip()
    assert rev(rebuilt['paired_base']+'^{tree}')==rev(oid+'^{tree}')
    assert rev(oid+'^1').decode()==original['historical_base']
    assert json.loads(plan)['base']==oid
    (area/'plan.json').write_bytes(plan)

def add_historical_lock(host, area, identity, pin, env, historical_files=None):
    """Put the selected historical release on both sides of the original content delta."""
    import tempfile
    lock = 'Meta/tools-release.json'
    def git(*args, data=None, environment=env):
        return run('git', *args, cwd=host, env=environment, data=data)
    blob = git('hash-object', '-w', '--stdin', data=pin).decode().strip()
    historical_files = historical_files or {}
    replacements = {}
    for path, (selected, historical) in historical_files.items():
        oid = git('hash-object', '-w', '--stdin', data=historical).decode().strip()
        replacements[path] = (selected, oid)
    def locked_tree(tree):
        assert not git('ls-tree',tree,'--',lock)
        with tempfile.TemporaryDirectory(dir=area) as temp:
            scoped = dict(env, GIT_INDEX_FILE=str(Path(temp)/'index'))
            git('read-tree',tree,environment=scoped)
            git('update-index','--add','--cacheinfo',f'100644,{blob},{lock}',environment=scoped)
            for path, (selected, oid) in replacements.items():
                assert git('show', tree+':'+path) == selected
                git('update-index','--cacheinfo',f'100644,{oid},{path}',environment=scoped)
            return git('write-tree',environment=scoped).decode().strip()
    base_tree = locked_tree(identity['paired_base']+'^{tree}')
    head_tree = locked_tree(identity['paired_head_tree'])
    base = git('-c','user.name=Benchmark','-c','user.email=benchmark@invalid','commit-tree',base_tree,
               '-p',identity['historical_base'],'-m','Install the historical release on the paired comparison base').decode().strip()
    flags = ['diff-tree','--no-commit-id','--raw','--no-abbrev','--no-renames','-r','-z']
    delta = git(*flags,base,head_tree)
    assert delta and delta == git(*flags,identity['paired_base'],identity['paired_head_tree'])
    git('read-tree','--reset','-u',head_tree)
    assert git('write-tree').decode().strip() == head_tree and (host/lock).read_bytes() == pin
    for path, (_, historical) in historical_files.items():
        assert git('show',base+':'+path) == (host/path).read_bytes() == historical
    return base
