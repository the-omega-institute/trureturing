"""Replay the public research test data readers and each individual withdrawal."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

def invoke(root,out,label,entry,args):
    child=subprocess.run([sys.executable,str(root/entry),*args],cwd=root,capture_output=True,timeout=300,
                         env=os.environ|{'PYTHONDONTWRITEBYTECODE':'1'})
    out.mkdir(parents=True,exist_ok=True)
    (out/(label+'.stdout')).write_bytes(child.stdout)
    (out/(label+'.stderr')).write_bytes(child.stderr)
    return {'exit':child.returncode,'stdout':sha256(child.stdout).hexdigest(),'tail':child.stderr.decode().splitlines()[-1:]}

def exercise(subject,out,record):
    skill=(subject/'skills/autonomous-research/SKILL.md').read_text()
    guide,=re.findall(r'\[the open-problem guide\]\((https://github\.com/the-omega-institute/trureturing-tools/blob/[0-9a-f]{40}/tools/scripts/agent/openproblem/README\.md)\)',skill)
    ref=guide.split('/blob/')[1].split('/',1)[0]
    assert ref==record['candidate_source'] and not (subject/'tools').exists() and not (subject/'Meta/tools-release.json').exists()
    with tempfile.TemporaryDirectory() as tmp:
        original=Path(tmp)/'source'
        def git(*args):return subprocess.check_output(['git','-C',original,*args])
        original.mkdir();git('init','-q')
        git('sparse-checkout','init','--cone')
        git('sparse-checkout','set','tools/scripts/agent/openproblem')
        git('remote','add','origin','https://github.com/the-omega-institute/trureturing-tools.git')
        data=record['active_controls']
        scope='tools/scripts/agent/openproblem'
        projects={'historical':record['historical'],'selected':ref,'dev':data['ordinary']}
        for name,commit in projects.items():
            git('fetch','--quiet','--no-tags','--depth=1','--filter=blob:none','origin',commit)
            assert git('rev-parse','FETCH_HEAD').decode().strip()==commit
            git('checkout','--quiet','--detach',commit)
            app=original/scope
            assert 'briefgen/testdata/' in (app/'README.md').read_text()
            raw={p.name:sha256(p.read_bytes()).hexdigest() for p in (app/'briefgen/testdata').glob('*.json')}
            assert raw==data['files']
            cases={'all-briefs':('briefgen/selftest.py',['--selftest']),
                   'all-chains':('chains/selftest.py',['--selftest']),
                   'standing':('standing-check.py',['--selftest']),
                   'postb3':('briefgen/postb3.sh',['--selftest']),
                   'review':('briefgen/review.sh',['--selftest'])}
            results={}
            for case,(entry,args) in cases.items():
                if entry.endswith('.sh'):
                    entry,args='briefgen/selftest.py',[str(app/entry)]
                result=invoke(app,out/name,case,entry,args)
                assert result['exit']==(1 if case=='all-briefs' else 0),(name,case,result)
                if case=='all-briefs':
                    assert result['tail']==data['scope_control']['previous']['tail']
                elif case=='standing':
                    assert b'STANDING_SELFTEST cases=35 failed=0' in (out/name/(case+'.stdout')).read_bytes()
                results[case]=result
            (out/name/'result.json').write_text(json.dumps(results,indent=2)+'\n')
        # The three immutable sources expose the same bytes. Exercise individual file losses against the active one.
        for filename,consumers in {
            'golden.json':[('briefgen/selftest.py',[str(app/'briefgen/review.sh')])],
            'input.json':[('standing-check.py',['--selftest']),('chains/selftest.py',['postb-reviews'])],
            'text.json':[('briefgen/selftest.py',[str(app/'briefgen/rehead.py')])],
        }.items():
            file=app/'briefgen/testdata'/filename
            for i,(entry,args) in enumerate(consumers):
                folder=out/'controls'/(filename+'-'+str(i))
                before=invoke(app,folder,'selected',entry,args)
                moved=file.with_suffix('.withdrawn');file.rename(moved)
                try:withdrawn=invoke(app,folder,'withdrawn',entry,args)
                finally:moved.rename(file)
                assert before['exit']==0 and withdrawn['exit']!=0 and filename in withdrawn['tail'][-1]
                restored=invoke(app,folder,'restored',entry,args);assert restored==before
                (folder/'result.json').write_text(json.dumps({'selected':before,'withdrawn':withdrawn,'restored':restored},indent=2)+'\n')
        repair=data['repair'];orig={p:(app/p).read_bytes() for p in ('briefgen/selftest.py','briefgen/testdata/golden.json')}
        git('fetch','--quiet','--no-tags','--depth=1','--filter=blob:none','origin',repair)
        for label,enabled in [('repair',True),('rollback',False),('restored',True)]:
            for p,content in orig.items():
                (app/p).write_bytes(git('show',repair+':'+scope+'/'+p) if enabled else content)
            result=invoke(app,out/'repair',label,'briefgen/selftest.py',['--selftest'])
            assert result['exit']==(0 if enabled else 1),(label,result)
            (out/'repair'/(label+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    assert not (subject/'tools').exists()
