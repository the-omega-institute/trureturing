"""Run the real Make prerequisite, invalid requests, and an actual nonempty Omega consumer."""
from pathlib import Path
import json, os, subprocess, shutil
w=Path.cwd();out=Path(os.environ['ADMISSION_RESULTS']);out.mkdir(exist_ok=True)
before=os.environ['ADMISSION_ROLLBACK'];after=os.environ['ADMISSION_HEAD']
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def park():
    # The former installer can leave its empty cache directory after rejecting the missing pin.
    for name in ['tools','build/tools-releases']:
        p=w/name
        if p.exists():
            target=out/('preceding-'+p.name)
            assert not target.exists()
            p.rename(target)
rows={}
def run(label,args,paths=None,scope=None):
    env=os.environ.copy()
    for name in ['CI_EXPECTED_BASE','OMEGA_SCOPE_FILE','CI_CHANGED_PATHS_FILE']:env.pop(name,None)
    source=out/'changed.paths';source.unlink(missing_ok=True)
    if paths is not None:source.write_bytes(paths)
    env['CI_CHANGED_PATHS_FILE']=str(source)
    if scope is not None:
        plan=out/'scope.json';plan.write_text(json.dumps(dict(consumers=scope,verify_release=False))+'\n')
        env['OMEGA_SCOPE_FILE']=str(plan)
    with (out/(label+'.stdout')).open('wb') as stdout,(out/(label+'.stderr')).open('wb') as stderr:
        proc=subprocess.run(['make','ci-unit',*args],cwd=w,env=env,stdout=stdout,stderr=stderr)
    stdout=(out/(label+'.stdout')).read_text(errors='replace').splitlines()
    stderr=(out/(label+'.stderr')).read_text(errors='replace').splitlines()
    checks=[json.loads(line[9:]) for line in stdout if line.startswith('CI_CHECK ')]
    v=rows[label]=dict(exit=proc.returncode,checks=checks,tail=stderr[-5:])
    (out/(label+'.json')).write_text(json.dumps(v,indent=2)+'\n');print(label,v,flush=True)
    return v
assert git('diff','--name-only',before,after)=='Makefile'
git('switch','--quiet','--detach',before)
unit=['UNIT=omega-consumer']
prior=run('previous-make',unit,b'README.md\0')
assert prior['exit'] and not prior['checks'] and any('install-tools' in s for s in prior['tail'])
park();git('switch','--quiet','--detach',after)
for label,payload,code in [('docs',b'README.md\0',0),('empty',b'',0),('malformed',b'README.md',2),('missing',None,2)]:
    res=run(label,unit,payload)
    assert res['exit']==code and res['checks'][-1]['check']=='omega-consumer',res
for label,args in [('omitted',[]),('unknown',['UNIT=unregistered-unit'])]:
    res=run(label,args)
    assert res['exit']==2 and not res['checks'] and any('unknown unit:' in line for line in res['tail']),res
# An explicit scope is accepted by both the hosted and local Make entry. Its nonempty
# consumer goes through the strict and official compiler backends.
names=['D5.S3.Arith.EuclidLemma']
hit=run('euclid-both-backends',unit,scope=names)
assert not (w/'Meta/tools-release.json').exists() and not (w/'tools').exists() and not (w/'build/tools-releases').exists()
(out/'observations.json').write_text(json.dumps(dict(before=before,after=after,rows=rows),indent=2)+'\n')
assert hit['exit']==0 and hit['checks'][-1]['check']=='omega-consumer' and hit['checks'][-1]['raw_exit']==0,hit

results=json.loads((w/'.lake/build/omega-checks/selected-official-axioms.json').read_bytes())
module=names[0]
assert module in results['consumerModules'] and module not in results['mathlibOnly']
assert any(row['module']==module and row['name'].endswith('.euclid_prime_dvd_mul') for row in results['declarations'])
shutil.copy2(w/'.lake/build/omega-checks/selected-official-axioms.json',out/'selected-official-axioms.json')

"""Compare the other registered unit and the historical installer on the Make change."""
import hashlib
import json
import os
from pathlib import Path
import subprocess


host = Path.cwd()
out = Path(os.environ["ADMISSION_RESULTS"])
out.mkdir(exist_ok=True)
before = os.environ["ADMISSION_ROLLBACK"]
after = os.environ["ADMISSION_HEAD"]
rows = {}


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def run(label, revision, unit):
    git("switch", "--detach", "--quiet", revision)
    changed = out / "docs.paths"
    changed.write_bytes(b"README.md\0")
    env = os.environ | {"CI_CHANGED_PATHS_FILE": str(changed)}
    for name in ("OMEGA_SCOPE_FILE", "CI_EXPECTED_BASE"):
        env.pop(name, None)
    result = subprocess.run(["make", "ci-unit", "UNIT=" + unit], env=env, capture_output=True)
    for name in ("stdout", "stderr"):
        (out / f"{label}.{name}").write_bytes(getattr(result, name))
    messages = (result.stdout + b"\n" + result.stderr).splitlines()
    findings = [line for line in messages if line.startswith(b"FILEMAP-")]
    assert not any(line.startswith(b"INFRASTRUCTURE_FAILURE") for line in messages), label
    checks = [json.loads(line[9:]) for line in messages if line.startswith(b"CI_CHECK ")]
    assert checks[-1]["check"] == unit
    row = {"revision": revision, "exit": result.returncode, "checks": checks,
           "findings": len(findings), "sha256": hashlib.sha256(b"\n".join(findings)).hexdigest()}
    rows[label] = row
    print(label, row, flush=True)
    return row


assert git("diff", "--name-only", before, after) == "Makefile"
assert not (host / "tools").exists() and not (host / "build/tools-releases").exists()
for name, revision in (("preceding", before), ("candidate", after)):
    row = run(name + "-retired-filemap", revision, "filemap")
    assert row["exit"] == 2 and row["findings"] > 0
    assert not any((host / name).exists() for name in ("tools", "build/tools-releases", "Meta/tools-release.json"))
for name, revision in (("preceding", before), ("candidate", after)):
    original = git("rev-parse", revision + "^")
    assert git("diff", "--name-status", original, revision) == "D\tMeta/tools-release.json"
    for unit in ("filemap", "omega-consumer"):
        row = run(name + "-aggregate-" + unit, original, unit)
        assert row["exit"] == row["findings"] == row["checks"][-1]["raw_exit"] == 0
        assert (host / "tools").is_dir() and (host / "build/tools-releases").is_dir()
for suffix in ("retired-filemap", "aggregate-filemap", "aggregate-omega-consumer"):
    lhs = rows["preceding-" + suffix]
    rhs = rows["candidate-" + suffix]
    assert all(lhs[k] == rhs[k] for k in ("exit", "checks", "findings", "sha256"))
result = out / "comparison.json"
temp = result.with_suffix(".tmp")
temp.write_text(json.dumps(rows, indent=2) + "\n")
temp.replace(result)
