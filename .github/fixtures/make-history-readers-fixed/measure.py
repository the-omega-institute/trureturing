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

"""Run the actual repaired Make and admission against one real edited Lean source."""
from pathlib import Path
import hashlib,json,os,subprocess
def replay_leaf(out,row,save):
    name='D5.S0.Conventions.TotalCode'
    head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    assert head==row['revision']
    source,=[Path(k) for k in subprocess.check_output(['git','ls-files','*TotalCode.lean'],text=True).splitlines() if k.endswith('D5/S0/Conventions/TotalCode.lean')]
    source.write_bytes(source.read_bytes()+b'\n')
    assert subprocess.check_output(['git','diff','--name-only','HEAD'],text=True).splitlines()==[str(source)]
    cmd=['make','test','BASE='+head]
    orig=Path('Makefile').read_bytes()
    assert orig.count(b'test gate: resolve_report_workspace =')==1 and orig.count(b'test gate: bind_report_workspace =')==1
    with (out/'leaf-admission.log').open('wb') as stream:
        child=subprocess.run(cmd,stdout=stream,stderr=subprocess.STDOUT)
    log=(out/'leaf-admission.log').read_bytes()
    if child.returncode:print(log[-3600:].decode(errors='replace'),flush=True)
    row['workspace_leaf']=dict(argv=cmd,exit=child.returncode,base=head,path=str(source),log_sha256=hashlib.sha256(log).hexdigest())
    save()
    assert child.returncode==0
    assert b'LEAN_INSPECTOR_PHASE phase=report status=completed exit=0' in log
    stages=[json.loads(l) for l in log.splitlines() if l.startswith(b'{"event":"gate_stage_timing"')]
    assert any(s['stage']=='lean-report-load' and s['status']=='passed' for s in stages)
    subprocess.run(['git','restore','--',str(source)],check=True)
    assert not subprocess.check_output(['git','diff','--name-only','HEAD'])
    row['workspace_leaf']['stages']=stages
    save()

"""Use the released direct producer to validate and install current-tree Lake report triplets."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import os
import stat
import subprocess
import tempfile
import time


def check_report_workspace():
    assert not any(os.path.lexists(path) for path in (
        'tools', 'Meta/tools-release.json', 'build/tools-releases'))
    assert not subprocess.check_output(['git', 'ls-tree', 'HEAD', '--', 'tools'])
    assert not subprocess.check_output(['git', 'diff', '--name-only', 'HEAD'])


def park_report_workspace(out, label):
    tools = Path('tools')
    cache = Path('build/tools-releases')
    entries = []
    for root in (tools, cache):
        if not os.path.lexists(root):
            continue
        assert root.is_dir() and not root.is_symlink(), root
        for path in sorted(root.rglob('*')):
            entries.append([path.as_posix(), stat.filemode(path.lstat().st_mode)])
    receipt = out / ('generated-report-tools-' + label + '.json')
    receipt.write_text(json.dumps(entries) + '\n')
    assert not os.path.lexists(tools / '.release-sha256'), 'historical installation stamp'
    assert not os.path.lexists('Meta/tools-release.json'), 'historical checkout lock'
    if os.path.lexists(cache):
        lock = cache / 'install.lock'
        assert list(cache.iterdir()) == [lock], entries
        assert stat.S_ISREG(lock.lstat().st_mode) and lock.stat().st_size == 0, entries
    for root in (tools, cache):
        if os.path.lexists(root):
            destination = Path(os.environ['RUNNER_TEMP']) / ('generated-' + root.name + '-' + label)
            assert not os.path.lexists(destination) and not destination.resolve().is_relative_to(Path.cwd())
            root.rename(destination)
    check_report_workspace()
    return dict(label=label, entries=len(entries), sha256=hashlib.sha256(receipt.read_bytes()).hexdigest())


def produce_current_reports(out, row, plan, save, sample=False):
    check_report_workspace()
    sample_name = 'D5.S0.Conventions.TotalCode'
    assert sample_name in plan['targets'] and not plan['definitions'] and not plan['paths']
    roots = [sample_name] if sample else plan['targets']
    batches = [[]]
    chars = 0
    for name in roots:
        amount = len(name) + 1
        if chars + amount > 60000:
            batches.append([])
            chars = 0
        batches[-1].append(name)
        chars += amount
    if not sample:
        assert [len(batch) for batch in batches] == [1081,987,935,1024,1020,837,899]
    collected = []
    row['direct_prewarm'] = collected
    row['parked_report_workspaces'] = []
    for i, batch in enumerate(batches):
        with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as folder:
            cwd = Path(folder)
            targets = 'LEAN_TARGETS=' + ' '.join(sorted(set(batch)))
            env = dict(os.environ, FULL_BUILD='0', LEAN_NUM_THREADS='1')
            assert 'STRATALINT_SCOPED_REPORT_DRIVER' not in env
            subprocess.run(['make','lean-report-prepare',targets],env=env,check=True)
            modes = ['direct', 'installed'] if sample else ['direct']
            tables = {}
            for driver in modes:
                if driver == 'installed':
                    row['parked_report_workspaces'].append(park_report_workspace(out, 'direct-sample'))
                    save()
                    subprocess.run(['make','lean-report-prepare',targets],env=env,check=True)
                event = dict(index=i, driver=driver, roots=len(batch))
                collected.append(event)
                save()
                report = cwd / (driver + '.json')
                logs = cwd / (driver + '-logs')
                private = env | dict(LEAN_REPORT=str(report),STRATALINT_LEAN_REPORT_LOG_DIR=str(logs))
                if driver == 'direct':
                    private['STRATALINT_SCOPED_REPORT_DRIVER'] = 'direct'
                started = time.monotonic()
                with (out / f'prewarm-{i}-{driver}.log').open('w') as log:
                    child = subprocess.run(['make','lean-report-scoped',targets],env=private,stdout=log,stderr=subprocess.STDOUT)
                event.update(exit=child.returncode, seconds=time.monotonic()-started)
                save()
                if child.returncode:
                    print((out / f'prewarm-{i}-{driver}.log').read_text(errors='replace')[-1500:],flush=True)
                    child.check_returncode()
                data = json.loads(report.read_bytes())
                assert data['modules'] and len({m['module'] for m in data['modules']}) == len(data['modules'])
                event['modules'] = len(data['modules'])
                with report.open('rb') as stream:
                    event['sha256'] = hashlib.file_digest(stream, 'sha256').hexdigest()
                if sample:
                    tables[driver] = {m['module']: m for m in data['modules']}
                del data
                counts = Counter()
                module_work = logs/'module-work.jsonl'
                if module_work.is_file():
                    for line in module_work.read_text().splitlines():
                        value=json.loads(line)
                        counts[(value.get('operation'), value.get('source',''))] += 1
                event['work'] = {'/'.join(k):v for k,v in counts.items() if k[0]}
                source_log = (out / f'prewarm-{i}-{driver}.log').read_text(errors='replace')
                event['log_sha256'] = hashlib.sha256((out / f'prewarm-{i}-{driver}.log').read_bytes()).hexdigest()
                scoped = [json.loads(l.split(' ',1)[1]) for l in source_log.splitlines() if l.startswith('LEAN_INSPECTOR_SCOPED_WORK ')]
                if scoped:
                    event['extracted'] = scoped[-1]['extracted_modules']
                save()
                print('FIXED_PRODUCER_PREWARM '+json.dumps(event,sort_keys=True),flush=True)
            if sample:
                assert tables['direct'] == tables['installed']
                assert collected[0]['sha256'] == collected[1]['sha256']
                assert collected[0]['work'].get('reuse/staged',0) > 0
                assert collected[1].get('extracted') == 0
    row['parked_report_workspaces'].append(park_report_workspace(out, 'after-prewarm'))
    save()
    return collected

"""Stage verified public report ZIPs for the scoped producer's independent input check."""
from collections import defaultdict
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time


def stage_report_candidates(binary, plan, provenance, sample=None):
    root = Path.cwd()
    issuer = binary.resolve().parent.parent / 'lib/lake-seed/3965a19507e1736dfd1a6239cd9b0d0b4c12df32/tools/scripts/worktree'
    source_hashes = {
        'lean_module_cache.py': '83aee85c57129828df0c0e2ec28cea220e78379325a4d56a25adcb5d6442fd90',
        'lean_module_shards.py': '9355bf26a58cd40a7c4aa275e34adb0512f1de0c0df5bf07ef7120c10cfd19db',
        'lean_module_remote.py': 'e355aaf0143a0d730563e55634996b344a4268758faf04c00db17b8c54174796',
        'lean_artifact_inventory.py': '0f42eec918128ecefceaf20ab3eb16ca5fae428c0bff153968c0568aafe30487',
    }
    for name, digest in source_hashes.items():
        assert hashlib.sha256((issuer / name).read_bytes()).hexdigest() == digest
    sys.path.insert(0, str(issuer))
    from lean_module_cache import downloaded_shards
    from lean_module_remote import Remote
    from lean_module_shards import Module, restore_shard
    report_sha = '4080bac6f333382282fe9116432a19942456148a1ab623c096873eb5bb6515db'
    tag = provenance['tag'] + '-report'
    repository = 'repos/the-omega-institute/trureturing/'
    release = json.loads(subprocess.check_output(['gh', 'api', repository + 'releases/tags/' + tag]))
    asset, = [a for a in release['assets'] if a['name'] == 'index.json']
    assert release['id'] == 471033753 and release['tag_name'] == tag
    assert asset['id'] == 840260647 and asset['label'] == 'verified-report-index' and asset['digest'] == 'sha256:' + report_sha
    payload = subprocess.check_output(['gh', 'api', '-H', 'Accept: application/octet-stream', repository + 'releases/assets/' + str(asset['id'])])
    assert hashlib.sha256(payload).hexdigest() == report_sha
    index = json.loads(payload)
    assert index['kind'] == 'report' and index['version'] == tag
    assert index['source'] == provenance['producer'] and index['compiler_version'] == provenance['tag']
    targets = index['targets']
    roots = [sample] if sample else plan['targets']
    assert not sample or sample in plan['targets']
    pending = list(set(roots) & targets.keys())
    names = set()
    while pending:
        name = pending.pop()
        if name in names:
            continue
        names.add(name)
        pending.extend(dep for dep in targets[name]['deps'] if dep in targets and dep not in names)
    assert len(names) == (1 if sample else 19228)
    source_paths = set(subprocess.check_output(['git', 'ls-files', '-z', '--', 'D5', 'Reg', 'Trureturing.lean']).decode().split('\0'))
    modules = {}
    selected = defaultdict(list)
    for name in sorted(names):
        assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', name)
        source = Path(*name.split('.')).with_suffix('.lean')
        assert source.as_posix() in source_paths and (root / source).is_file()
        package = 'reg' if source.parts[0] == 'Reg' else 'trureturing'
        modules[name] = Module(package, source, Path('.'), report=True)
        selected[targets[name]['shard']].append(name)
    dest = root / '.lake/build'
    stage = dest / 'lean-inspector/report-candidates'
    remote = Remote(root, time.monotonic() + 7200, kind='report')
    rows = []
    with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
        for shard, members, desc, archive, transport, byte_count, _ in downloaded_shards(index, selected, 'report', remote, temp):
            # Candidate-only mode exposes ZIPs to the native source, export, trace and projection check.
            result = restore_shard(archive, desc, members, modules, dest, root=root, kind='report',
                                   report_candidates=members, projection_receipts=True)
            assert not result and all((stage / (name + '.zip')).is_file() for name in members)
            rows.append(dict(shard=shard, sha256=desc['sha256'], count=len(members), bytes=archive.stat().st_size, transport=transport))
            archive.unlink()
    receipt = dict(source=index['source'], tag=tag, index=report_sha, issuer=source_hashes,
                   current_source=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                   modules=len(modules), by_shard=rows)
    assert len(modules) == sum(row['count'] for row in rows) == len(names)
    if sample:
        assert len(rows) == 1 and rows[0]['bytes'] == index['shards'][targets[sample]['shard']]['bytes']
    else:
        assert len(rows) == 450 and sum(row['bytes'] for row in rows) == 2884986549
    return receipt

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
    selected_plan = '99f8a978e8b4679c188c388430a387ebcfb86574f4d1c9531317b3f193a428fa'
    plan_url = 'repos/the-omega-institute/trureturing/actions/artifacts/16023657319/zip'
    plan_zip = subprocess.check_output(['gh', 'api', plan_url])
    assert sha(plan_zip) == 'd012bec222f66254d65dc30adca10eaf4de33032944b712fc974667e23edec32'
    with zipfile.ZipFile(io.BytesIO(plan_zip)) as package:
        raw = package.read('plan.json')
        selection = json.loads(package.read('selection.json'))
    assert sha(raw) == selected_plan == selection['plan_digest']
    assert selection['origin'] == row['base']
    assert selection['producer'] == 'd4691aec541adb5fec0488976dd56217075701af'
    assert selection['index_digest'] == 'sha256:60d8ba310025a6452029979e3bc904b96ace2d02c9521e854ec0b1a53f78066c'
    plan = json.loads(raw)
    roots = ['D5.S0.Conventions.TotalCode']
    assert len(plan['targets']) == 6783 and len(plan['programs']) == 142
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
    assert sha(binary.read_bytes()) == 'f85ffdbf28c0249d6c124b841e3974236971fc9e98f3a69daab354cbdac89637'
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
        'plan_run': 47735555052, 'plan_artifact': 16023657319, 'plan_sha256': selected_plan,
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
    provenance['report_candidates'] = stage_report_candidates(binary, plan, provenance, sample='D5.S0.Conventions.TotalCode')
    save()
    produce_current_reports(out, row, plan, save, sample=True)
    assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
    assert not subprocess.check_output(['git','diff','--name-only','HEAD'])

prepare(out,row,save)
started=time.monotonic()
replay_leaf(out,row,save)
