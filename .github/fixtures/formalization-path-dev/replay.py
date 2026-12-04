from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess
import tempfile

out=Path(os.environ['RUNNER_TEMP'])/'capacity-results'
out.mkdir()
revs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback')}
skill='skills/codex-formalize/SKILL.md'
script='tools/scripts/report/report-supervisor.sh'
prof='Meta/lean-build-workspace'
component='trureturing-compiled-judge-runtime'
rows={}
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def entry(ref):
    doc=git('show',ref+':'+skill)
    before=doc.split('Only when isolation requires creating a tree',1)[0]
    return before.rsplit('```sh\n',1)[1].split('\n```',1)[0]
def checkout(k):
    git('switch','--quiet','--detach',revs[k])
    assert not git('status','--porcelain')
def sample(group,k,supervisor):
    source=entry(revs[k])
    for env_name,pre in [('normal','/usr/bin:/bin:/usr/sbin:/sbin'),('trimmed','/usr/bin:/bin')]:
        for child_rc in (0,7):
            label=f'{group}-{env_name}-{child_rc}'
            custom=str(out/'chosen-tools')
            command=source+'\nsetup=$?\nprintf "setup=%s\\npath=%s\\n" "$setup" "$PATH"\ntest "$setup" = 0 || exit "$setup"\n/bin/bash "$1" --role formalization -- /bin/sh -c "exit $2"'
            result=subprocess.run(['/bin/sh','-c',command,'formalization',str(supervisor),str(child_rc)],
                    env=os.environ|{'PATH':custom+':'+pre,'STRATALINT_SUPERVISOR_ROOT':str(out/('state-'+label))},capture_output=True)
            stdout=result.stdout.decode();stderr=result.stderr.decode()
            for suffix,data in [('stdout',stdout),('stderr',stderr)]:(out/(label+'.'+suffix)).write_text(data)
            assert stdout.startswith('setup=0\npath='+custom+':'+pre)
            new='/usr/bin/getconf PATH' in source
            expected=2 if platform.system()=='Darwin' and not new and env_name=='trimmed' else child_rc
            assert result.returncode==expected,(label,result.returncode,stdout,stderr)
            if expected==2:assert 'lsof is required' in stderr
            if new:assert stdout.splitlines()[1].endswith(subprocess.check_output(['/usr/bin/getconf','PATH'],text=True).strip()) and 'No such file' not in stderr
            rows[label]={'exit':result.returncode,'setup':0,'lsof_refusal':'lsof is required' in stderr,'missing_source':'local-harness-gate.sh' in stderr}
            print(label,result.returncode,flush=True)
assert git('diff','--name-only',revs['retired'],revs['rollback'])==skill
checkout('retired')
subprocess.run(['mise','-q','-C',prof,'install','http:'+component],check=True)
executable=Path(subprocess.check_output(['mise','-C',prof,'which','--tool','http:'+component,component],text=True).strip())
installed=executable.parent/script
assert installed.is_file()
sample('retired','retired',installed)
checkout('rollback')
assert entry(revs['rollback'])==entry(revs['base'])
sample('rollback','rollback',installed)
assert not Path('tools').exists() and not Path('Meta/tools-release.json').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
checkout('base')
subprocess.run(['make','install-tools'],check=True)
pin=json.loads(Path('Meta/tools-release.json').read_bytes())
asset=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
assert hashlib.sha256(asset.read_bytes()).hexdigest()==pin['sha256']
sample('historical','base',Path(script).resolve())
checkout('head')
sample('candidate','head',installed)
(out/'results.json').write_text(json.dumps(dict(**revs,platform=platform.system(),rows=rows,historical_pin=pin,
     installed_sha256=hashlib.sha256(installed.read_bytes()).hexdigest()),indent=2)+'\n')
