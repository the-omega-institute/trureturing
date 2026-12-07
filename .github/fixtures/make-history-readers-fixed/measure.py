"""Run one plain Make default on an independently clean fixed host."""
from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import time

out=Path(os.environ['RUNNER_TEMP'])/'fixed-prefetch-result'
out.mkdir()
refs=json.loads(os.environ['HISTORY_STRICT_REFS'])
case=os.environ['HISTORY_STRICT_CASE']
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save():
    p=out/'result.part';p.write_text(json.dumps(row,indent=2)+'\n');p.replace(out/'result.json')
keys=('BASE','CHECK_BASE','FULL_BUILD','STRATALINT_ACCEPT_COLD_BUILD','LEAN_NUM_THREADS','LAKE_ARTIFACT_CACHE','LAKE_RESTORE_ARTIFACTS','LAKE_CACHE_DIR','STRATALINT_CACHE_WRITES')
assert not any(key in os.environ for key in keys)
assert git('rev-parse','HEAD')==refs[case] and git('rev-parse','origin/dev')==refs['origin'] and git('status','--porcelain')==''
assert not any(Path(s).exists() for s in ('tools','Meta/tools-release.json','.lake','build/tools-releases'))
pin=json.loads(git('show',refs['origin']+':Meta/tools-release.json'))
row={'case':case,'revision':refs[case],'base':refs['origin'],'pin':pin,'argv':['make','test'],'env':{key:os.environ.get(key) for key in keys},'platform':os.uname().sysname,'arch':os.uname().machine,'markers':[],'downstream':[],'timed_out':False,'exit':None}
save()

manifest = json.loads(Path('lake-manifest.json').read_bytes())
mathlib, = [pkg for pkg in manifest['packages'] if pkg['name'] == 'mathlib']
assert mathlib['rev'] == '56a005855ea17e0b0958f73ec801ae140b0a1679'
subprocess.run(['lake', 'exe', 'cache', 'get', 'Mathlib'], check=True)
mathlib_dir = Path('.lake/packages/mathlib')
assert git('-C', str(mathlib_dir), 'rev-parse', 'HEAD') == mathlib['rev']
assert (mathlib_dir / '.lake/build/lib/lean/Mathlib/Init.olean').is_file()
assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
assert not list(Path('.lake/build').rglob('*.olean'))
assert not git('diff', '--name-only', 'HEAD')
row['mathlib_cache'] = {'source': mathlib['rev'], 'command': ['lake','exe','cache','get','Mathlib']}
save()

"""Install authenticated compiler products from the bound public release on the actual checkout."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile


def prepare(out, row, save):
    tmp = Path(os.environ['RUNNER_TEMP'])
    sha = lambda data: hashlib.sha256(data).hexdigest()
    artifact_id = int(os.environ['PLAN_ARTIFACT_ID'])
    archive_sha = os.environ['PLAN_ARTIFACT_SHA256'].removeprefix('sha256:')
    assert artifact_id > 0 and len(bytes.fromhex(archive_sha)) == 32
    original = Path(os.environ['RUNNER_TEMP']) / 'fixed-original-plan'
    raw = (original / 'plan.json').read_bytes()
    encoded_selection = (original / 'selection.json').read_bytes()
    assert sha(raw) == os.environ['PLAN_CONTENT_SHA256']
    assert sha(encoded_selection) == os.environ['PLAN_SELECTION_SHA256']
    selection = json.loads(encoded_selection)
    selected_plan = sha(raw)
    assert selection['plan_digest'] == selected_plan
    assert selection['candidate'] == refs['candidate'] and selection['origin'] == row['base']
    assert selection['tag'] == 'lean-modules-e326083413d2fbfcb30b1f961866f8723c231651' and selection['producer'] == 'lean-modules-e326083413d2fbfcb30b1f961866f8723c231651'.removeprefix('lean-modules-')
    assert selection['index_digest'] == 'sha256:2c20ddd2f20813096434689f59dd538f824e416a611fa460eccdcfb4d3709f3f'
    plan = json.loads(raw)
    roots = sorted(set(plan['targets']) | set(plan['programs']))
    assert roots and len(plan['targets']) == selection['fields']['targets']
    assert len(plan['programs']) == selection['fields']['programs']
    targets = tmp / 'fixed-compiler-targets'
    targets.write_text('\n'.join(roots) + '\n')

    # Install the released component outside the business checkout. Keep the two host pins in place.
    profile = tmp / 'fixed-project-cache-profile'
    profile.mkdir()
    mise = profile / 'mise.toml'
    mise.write_bytes((tmp / 'project-cache-profile.toml').read_bytes())
    assert sha(mise.read_bytes()) == 'c7279cb752fddebad628fc454706a68b3dba8a0c1de311f6acc7251e163e8190'
    env = os.environ | {'MISE_TRUSTED_CONFIG_PATHS': str(profile), 'MISE_CEILING_PATHS': str(tmp)}
    tool = 'http:trureturing-compiler-cache'
    subprocess.run(['mise', '-C', profile, 'install', tool], env=env, check=True)
    binary = Path(subprocess.check_output(['mise', '-C', profile, 'which', 'trureturing-compiler-publication', '--tool', tool], text=True, env=env).strip())
    assert binary.is_absolute() and os.access(binary, os.X_OK)
    assert sha(binary.read_bytes()) == {'Linux': 'e7b5e7adfdf85a2d2261047f64a7db90a75a1dcb530fb002752968d51ba0f5b5', 'Darwin': 'f85ffdbf28c0249d6c124b841e3974236971fc9e98f3a69daab354cbdac89637'}[os.uname().sysname]
    subprocess.run(['make', 'install-reg-interface'], check=True)
    # The default root Lake manifest does not include Reg's separate git dependency.
    reg_manifest = json.loads(Path('Reg/lake-manifest.json').read_bytes())
    interface, = [pkg for pkg in reg_manifest['packages'] if pkg['name'] == 'leanInspectorInterface']
    assert reg_manifest['packagesDir'] == '../.lake/packages' and interface['type'] == 'git'
    assert interface['url'] == 'https://github.com/the-omega-institute/trureturing-harness-lean'
    assert interface['inputRev'] == interface['rev'] == '6d62d51d68b590b4d7aece5cfe095c9bd086d0fc'
    checkout = Path('.lake/packages') / interface['name']
    if not checkout.is_dir():
        subprocess.run(['git', 'init', '--quiet', checkout], check=True)
        subprocess.run(['git', '-C', checkout, 'remote', 'add', 'origin', interface['url']], check=True)
        subprocess.run(['git', '-C', checkout, 'fetch', '--depth=1', '--no-tags', 'origin', interface['rev']], check=True)
        subprocess.run(['git', '-C', checkout, 'checkout', '--quiet', '--detach', 'FETCH_HEAD'], check=True)
    assert subprocess.check_output(['git', '-C', checkout, 'rev-parse', 'HEAD'], text=True).strip() == interface['rev']
    assert subprocess.check_output(['git', '-C', checkout, 'remote', 'get-url', 'origin'], text=True).strip() == interface['url']
    assert not subprocess.check_output(['git', '-C', checkout, 'status', '--porcelain'])
    assert (checkout / interface['subDir'] / interface['configFile']).is_file()
    runtime = Path(subprocess.check_output(['mise', '-C', 'Meta/report-prepare-workspace', 'exec', 'http:trureturing-compiled-judge-runtime', '--', '/usr/bin/which', 'trureturing-compiled-judge-runtime'], text=True, env=os.environ | {'MISE_ACTIVATE_AGGRESSIVE':'1'}).strip())
    reader = runtime.parent / 'managed/StrataLint.Lean.dll'
    assert runtime.is_absolute() and reader.is_file()

    provenance = {
        'plan_run': int(os.environ['GITHUB_RUN_ID']), 'plan_artifact': artifact_id, 'plan_archive_sha256': archive_sha, 'plan_sha256': selected_plan,
        'component': 'compiler-cache-v0.1.0-alpha.25.pr.235', 'component_sha256': sha(binary.read_bytes()),
        'reg_interface': {'revision': interface['rev'], 'url': interface['url']}, 'reader_sha256': sha(reader.read_bytes()), 'index_digest': selection['index_digest'],
        'producer': selection['producer'], 'tag': selection['tag'], 'roots': len(roots),
        'free_before': shutil.disk_usage('.').free, 'transfers': 0, 'bytes': 0,
    }
    row['project_cache'] = provenance
    save()
    command = [binary, 'restore-lake-seed', '--repository', Path.cwd(), '--targets-file', targets,
               '--utility-reader', reader, '--version', selection['tag']]
    child = subprocess.Popen(command, env=os.environ | {'LEAN_CACHE_OBSERVE':'1','STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS':'10800'},
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    stats = None
    with (out / 'project-cache.log').open('w') as log:
        for line in child.stdout:
            log.write(line)
            if line.startswith('LEAN_CACHE_OBSERVATION '):
                continue
            if line.startswith('LEAN_CACHE_TRANSFER '):
                transfer = json.loads(line.split(' ', 1)[1])
                if transfer['status'] == 'completed':
                    provenance['transfers'] += 1
                    provenance['bytes'] += transfer['archive_bytes']
                save()
            if line.startswith('{'):
                result = json.loads(line)
                if 'requested' in result and 'source' in result:
                    stats = result
            print(line.rstrip()[:1600], flush=True)
    status = child.wait()
    provenance.update(exit=status, stats=stats, free_after=shutil.disk_usage('.').free,
                      project_oleans=sum(1 for _ in Path('.lake/build').rglob('*.olean')),
                      registry_oleans=sum(1 for _ in Path('Reg/.lake/build').rglob('*.olean')))
    save()
    assert status == 0 and stats and stats['source'] == selection['producer']
    assert provenance['transfers'] > 0 and provenance['project_oleans'] > 0, provenance
    assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
    assert not subprocess.check_output(['git','diff','--name-only','HEAD'])

prepare(out,row,save)
started=time.monotonic()
with (out/'make.log').open('wb') as log:
    child=subprocess.Popen(row['argv'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
    def stop(*_):
        row['timed_out']=True
        save()
        os.killpg(child.pid,signal.SIGTERM)
        signal.signal(signal.SIGALRM,lambda *_:os.killpg(child.pid,signal.SIGKILL))
        signal.alarm(45)
    signal.signal(signal.SIGALRM,stop)
    signal.alarm(315*60)
    for line in child.stdout:
        log.write(line);log.flush()
        value=line.decode(errors='replace').rstrip()
        if value.startswith('CI_TEST_HISTORY '):row['markers'].append(value.removeprefix('CI_TEST_HISTORY '))
        elif value.startswith(('CI_PR_LEAN ','CI_LEAN ','CI_PLAN ','CI_CURRENT ','CI_READ_LEAN_PLAN ')):row['downstream'].append(value)
        if value.startswith(('CI_','COLD_BUILD_REFUSED','INFRASTRUCTURE_FAILURE','LEAN_CACHE ','make: ***','error:')):
            print(value[:1150],flush=True);save()
    row['exit']=child.wait();signal.alarm(0)
archive=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
row.update(seconds=round(time.monotonic()-started,2),after=sha(archive) if archive.is_file() else None,log_sha256=sha(out/'make.log'),tools=Path('tools').exists(),stamp=Path('tools/.release-sha256').read_text().strip() if Path('tools/.release-sha256').exists() else None)
save()
assert not row['timed_out'] and not git('diff','--name-only','HEAD')

assert row['exit']==0, row['exit']
