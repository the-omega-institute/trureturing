from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess
import sys

def exercise(objects, revisions, old, restored, label, source, cases, dest, credential_env=None):
    """Run the original and replacement against a private set of refs on the same Git object store."""
    dest.mkdir(parents=True,exist_ok=True)
    env_base=dict(credential_env or os.environ)
    env_base.update(GIT_NO_LAZY_FETCH='1',PYTHONDONTWRITEBYTECODE='1')
    table={}
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp);work=tmp/'repository';work.mkdir()
        def git(*args):return subprocess.check_output(['git','-C',work,*args],env=env_base)
        git('init','-q')
        (work/'.git/objects/info/alternates').write_text(str(objects)+'\n')
        git('update-ref','refs/remotes/origin/dev',revisions[label])
        git('update-ref','refs/remotes/origin/lane/math/op-dequatre',revisions['pr'])
        binaries=tmp/'cli';binaries.mkdir();missing=tmp/'without-gh';missing.mkdir()
        required=('git','grep','head','bash','python3')
        for name in required:
            program=shutil.which(name);assert program,name
            (missing/name).symlink_to(program)
        shim=binaries/'gh'
        shim.write_text("""#!/usr/bin/env python3
import os,sys
a=sys.argv[1:]
assert a[:2]==['pr','list'] and a[4:7]==['--state','open','--search'] and a[8:12]==['--limit','10','--json','number,title']
if os.environ.get('REPRODUCE_QUERY_FAILURE'):
    sys.stderr.write('failed to query open PRs\\n');sys.exit(1)
if a[7] in ('A343502','Dequatre','OeisA343502DivisorCountPrimes'):
    print(os.environ['HISTORICAL_PR'])
""");shim.chmod(0o755)
        for case,spec in cases.items():
            args=spec['args']; env=env_base|{'PATH':str(binaries)+os.pathsep+env_base['PATH'],'HISTORICAL_PR':source}
            if spec.get('missing_gh'):env['PATH']=str(missing)
            if spec.get('failure'):env['REPRODUCE_QUERY_FAILURE']='1'
            if 'base' in spec:env['PRIOR_ART_BASE']=spec['base']
            if 'repo' in spec:env['PRIOR_ART_REPO']=spec['repo']
            rows={}
            for name,cmd in [('original',['bash',str(old)]),('native',restored)]:
                cwd=tmp if spec.get('outside') else work
                prefix=[str(part).replace('{checkout}',str(cwd)) for part in cmd]
                p=subprocess.run([*prefix,*args],cwd=cwd,env=env,capture_output=True,timeout=250)
                (dest/f'{case}-{name}.stdout').write_bytes(p.stdout)
                (dest/f'{case}-{name}.stderr').write_bytes(p.stderr)
                rows[name]=(p.returncode,p.stdout,p.stderr)
            orig=rows['original'];now=rows['native']
            assert orig[0]==now[0]==spec['exit'],(label,case,orig,now)
            assert orig[1]==now[1],(label,case,orig[1],now[1])
            expected=orig[2].replace(b'usage: prior-art.sh <term>',b'usage: trureturing-prereg-readings repository-prior-art <term>')
            assert expected==now[2],(label,case,expected,now[2])
            summary=next((l for l in now[1].decode().splitlines() if l.startswith('PRIOR_ART_RESULT ')),None)
            if 'sentinel' in spec:assert summary==spec['sentinel'],(label,case,summary)
            table[case]=dict(exit=now[0],stdout=sha256(now[1]).hexdigest(),stderr=sha256(now[2]).hexdigest(),summary=summary)
    (dest/'accepted.json').write_text(json.dumps(table,indent=2)+'\n')
    return table

def suite():
    spec={
        'operator':dict(args=['A343502','Dequatre','OeisA343502DivisorCountPrimes'],exit=3),
        'theory-title':dict(args=['Actual oscillator differential graph'],exit=3),
        'foata':dict(args=['Foata'],exit=3),
        'empty':dict(args=['literal-never-in-source-oeis-3420975'],exit=0),
        'no-github':dict(args=['literal-never-in-source-oeis-3420975'],missing_gh=True,exit=0),
        'pr-failure':dict(args=['literal-never-in-source-oeis-3420975'],failure=True,exit=0),
        'branch-regex':dict(args=['[dD]equatre'],exit=3),
        'missing-base':dict(args=['Foata'],base='missing-prior-art-ref',exit=2),
        'outside':dict(args=['Foata'],outside=True,exit=2),
        'usage':dict(args=[],exit=2)}
    versions={'historical':spec,'installed':{k:v.copy() for k,v in spec.items()}}
    versions['historical']['operator']['sentinel']='PRIOR_ART_RESULT outcome=hits surfaces=4'
    versions['installed']['theory-title']['exit']=0
    return versions

if __name__=='__main__':
    area=Path(__file__).resolve().parent
    main=area.parents[4]
    refs={'historical':'3b4cd0c69f472dfaa2a36ea8365986d5a1e5a82a','installed':'5b8e56cafe83f464f64a4aaf98e7c3d6320a7129','pr':'6f714dd60932796a2e91d16bc9864902a8f12f03'}
    objects=Path(subprocess.check_output(['git','-C',main,'rev-parse','--path-format=absolute','--git-path','objects'],text=True).strip())
    pr=json.loads(subprocess.check_output(['gh','api','repos/the-omega-institute/trureturing/pulls/20182']))
    src=f"#{pr['number']} {pr['title']}"
    native=Path(sys.argv[1]).resolve()
    output=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else area/'native'
    allrows={}
    for label,cases in suite().items():
        original=area/('research-20182.sh' if label=='historical' else 'pre-retirement.sh')
        allrows[label]=exercise(objects,refs,original,[str(native),'repository-prior-art'],label,src,cases,output/label)
    (output/'accepted.json').write_text(json.dumps(dict(refs=refs,issue=src,rows=allrows),indent=2)+'\n')
    print({k:len(v) for k,v in allrows.items()})
