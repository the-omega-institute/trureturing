"""Replay the actual specification and its historical, withdrawn and restored modes on an ARM host."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile
from cold_replay import argv,checkout_clean,execute,replay,sha
from headroom_caller import SPEC,PROFILE,PROGRAM,COMMAND,ORIGINAL,command

config=json.loads((Path(__file__).parent/'inputs.json').read_bytes())
states=config['states']
here=Path.cwd()
scratch=Path(os.environ['RUNNER_TEMP'])
out=scratch/'capacity-evidence'
out.mkdir(exist_ok=True)
results={}


def checkout(ref):
    subprocess.run(['git','checkout','--detach','--quiet',ref],cwd=here,check=True)
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=here,text=True).strip()==ref


def action(key,args,expected=0):
    result=execute(here,out,key,args,os.environ)
    assert result['exit']==expected,(key,result,(out/(key+'.stderr')).read_text(errors='replace')[-1200:])
    return result


def match(key,ref,cmd,legacy):
    for margin in (0,50,1000):
        suffix=[ref]+([] if margin==50 else [str(margin)])
        old=action(key+'-original-'+str(margin),[*legacy,*suffix])
        new=action(key+'-public-'+str(margin),[*cmd,*suffix])
        assert old['stdout']==new['stdout'] and old['stderr']==new['stderr']
    return new


def new_mise_cache(name):
    for key,setting in [('MISE_DATA_DIR','data'),('MISE_STATE_DIR','state'),('MISE_CACHE_DIR','cache')]:
        os.environ[key]=str(scratch/name/setting)


def clean_package():
    for path in ('build/tools-releases','tools'):
        dest=here/path
        if dest.exists():shutil.rmtree(dest)


def filemap_checks():
    rows={}
    for state in ('head','previous_checker','restored_checker','corrupt','unrelated'):
        checkout(states[state])
        rows[state]={}
        for name,args in [('direct',['make','filemap-conform']),('unit',['make','ci-unit','UNIT=filemap'])]:
            label='filemap-'+state+'-'+name
            value=execute(here,out,label,args,os.environ)
            findings=sorted({line.decode() for ext in ('stdout','stderr') for line in (out/(label+'.'+ext)).read_bytes().splitlines()
                             if line.startswith(b'FILEMAP-')})
            if state in ('head','restored_checker'):
                assert value['exit']==0 and not findings,(label,findings)
            else:
                assert value['exit']==2 and findings,(label,value)
                if state=='previous_checker':
                    assert all(any(name in message for name in ('Meta/headroom-input.json:', 'Meta/headroom-input.rows.json:')) for message in findings)
                    assert any(message.startswith('FILEMAP-DATA-VERIFIER ') for message in findings)
                if state=='corrupt':
                    assert all(any(name in message for name in ('Meta/headroom-input.json:', 'Meta/headroom-input.rows.json:')) for message in findings)
                    assert any('FILEMAP-HEADROOM-INPUT' in message for message in findings)
                if state=='unrelated':
                    assert all('Meta/unrelated-capacity.json' in message for message in findings)
                    assert any(message.startswith('FILEMAP-DATA-VERIFIER ') for message in findings)
            rows[state][name]=dict(exit=value['exit'],findings=findings)
        assert rows[state]['direct']==rows[state]['unit']
    checkout(states['head'])
    return rows


def main():
    os.environ.update(MISE_TRUSTED_CONFIG_PATHS=str(here),MISE_CEILING_PATHS=str(here.parent),MISE_ACTIVATE_AGGRESSIVE='1')
    new_mise_cache('pinned-mise')
    checkout(states['base'])
    assert command((here/SPEC).read_text())==ORIGINAL
    action('install-original',[sys.executable,'-I','-B','.github/scripts/install-tools.py','--archive-only'])
    legacy=scratch/'original-headroom.sh'
    shutil.copyfile(here/'tools/scripts/agent/headroom.sh',legacy)
    assert sha(legacy.read_bytes())==config['legacy_sha256']
    initial=action('original',['bash',legacy,'HEAD'])
    assert initial['stdout']==config['expected']['reports']['50']
    clean_package()
    checkout(states['head'])
    entry=argv(here)
    current=action('current',entry)
    assert current['stdout']==initial['stdout']
    binary=Path(subprocess.check_output(['mise','-C',Path(PROFILE).parent,'which',PROGRAM,'--tool','http:'+PROGRAM],text=True).strip())
    key='macos-aarch64' if sys.platform=='darwin' else 'linux-aarch64'
    assert sha(binary.read_bytes())==config['release']['files'][key]['binary_sha256']
    results['binary']=sha(binary.read_bytes())
    results['filemap']=filemap_checks()
    plan=entry[:-1]
    for name,ref in [('historical_pin',states['base']),('tracked_tree',states['tracked'])]:
        results[name]=match(name,ref,plan,['bash',legacy])
    for k,tail in [('bad-revision',['refs/heads/__no_such_ref__']),('bad-margin',['HEAD','not-a-number'])]:
        a=action(k+'-historical',['bash',legacy,*tail],2)
        b=action(k+'-public',[*plan,*tail],2)
        assert a['stdout']==b['stdout']
    action('selftest',[*plan,'--selftest'])
    checkout(states['stale'])
    clean_package()
    invalid=action('stale-input',argv(here))
    assert invalid['stdout']==config['changed']['reports']['50']
    cache=here/'build/tools-releases'/(config['changed']['archive_sha256']+'.tar.gz')
    assert sha(cache.read_bytes())==config['changed']['archive_sha256']
    results['changed_pin']=dict(selected=config['changed']['source'],archive=config['changed']['archive_sha256'],observation=invalid)
    clean_package()
    checkout(states['retired'])
    new_mise_cache('cold-mise')
    cold=replay(here,out/'retired',config['expected'],os.environ)
    results['retired']=cold['projection']
    # A withheld first-release pin is measured in a new mise store, even on the same runner.
    checkout(states['rollback'])
    new_mise_cache('withdrawn-mise')
    assert not (here/PROFILE).exists()
    result=execute(here,out,'withdrawn',argv(here),os.environ)
    assert result['exit']!=0 and not (out/'withdrawn.stdout').read_bytes() and (out/'withdrawn.stderr').read_bytes()
    checkout_clean(here)
    results['rollback']=result
    checkout(states['restored'])
    revived=replay(here,out/'restored',config['expected'],os.environ)
    assert revived['projection']==cold['projection']
    results['restored']=revived['projection']
    (out/'results.json').write_text(json.dumps(results|{'states':states,'profile':cold['profile']},indent=2)+'\n')


if __name__=='__main__':main()
