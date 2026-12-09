"""Transfer only generated Lake outputs between preparation jobs on the same macOS checkout."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tarfile

LAKE_OUTPUTS = (Path('.lake/build'), Path('Reg/.lake/build'))


def disk_digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def safe_output(name):
    path = Path(name)
    if (str(path) != name or path.is_absolute() or '..' in path.parts
            or not any(path.is_relative_to(root) and path != root for root in LAKE_OUTPUTS)):
        raise ValueError('Unexpected Lake output '+name)
    if path.resolve() != Path.cwd() / path:
        raise ValueError('Lake output crosses a symlink '+name)
    return path


def inventory():
    result = {}
    for root in LAKE_OUTPUTS:
        for directory, _, names in os.walk(root):
            for name in names:
                path = Path(directory) / name
                meta = path.lstat()
                if stat.S_ISREG(meta.st_mode):
                    result[path.as_posix()] = (meta.st_size, meta.st_mtime_ns, meta.st_mode)
    return result


def write_delta(destination, names):
    with destination.open('wb') as stream:
        codec = subprocess.Popen(['zstd','-q','-1','-T2','-c'], stdin=subprocess.PIPE, stdout=stream)
        try:
            with tarfile.open(fileobj=codec.stdin, mode='w|', dereference=True) as archive:
                for name in sorted(names):
                    archive.add(safe_output(name), arcname=name, recursive=False)
        finally:
            codec.stdin.close()
            if codec.wait():
                raise RuntimeError('Failed to compress macOS preparation')


def apply_delta(source, names):
    codec = subprocess.Popen(['zstd','-q','-d','-c',source],stdout=subprocess.PIPE)
    remaining = set(names)
    try:
        with tarfile.open(fileobj=codec.stdout, mode='r|') as archive:
            for member in archive:
                if member.name not in remaining or not member.isreg():
                    raise ValueError('Unexpected preparation archive member '+member.name)
                remaining.remove(member.name)
                path = safe_output(member.name)
                path.parent.mkdir(parents=True,exist_ok=True)
                with path.open('wb') as sink:
                    shutil.copyfileobj(archive.extractfile(member),sink)
                path.chmod(member.mode & 0o777)
                os.utime(path,(member.mtime,member.mtime))
        # Consume the tar trailer before checking the decompressor.
        while codec.stdout.read(1024*1024):
            pass
    finally:
        codec.stdout.close()
        if codec.wait():
            raise RuntimeError('Failed to read macOS preparation')
    if remaining:
        raise ValueError('Incomplete macOS preparation')


def restore_checkpoint(folder, identity, stage, out, row):
    record = json.loads((folder / 'checkpoint.json').read_bytes())
    assert record['identity'] == identity and record['stage'] == stage
    archive = folder / 'delta.tar.zst'
    assert disk_digest(archive) == record['sha256']
    for name in record['removed']:
        safe_output(name).unlink(missing_ok=True)
    apply_delta(archive,record['files'])
    archive.unlink()
    archived = record['batches']
    assert [batch['index'] for batch in archived] == list(range(len(archived)))
    for batch in archived:
        assert batch['driver'] == 'direct' and batch['exit'] == 0
        name = 'prewarm-'+str(batch['index'])+'-direct.log'
        assert disk_digest(folder/name) == batch['log_sha256']
        shutil.copyfile(folder/name,out/name)
    parked, = record['parked']
    listing = 'generated-report-tools-after-prewarm.json'
    assert disk_digest(folder/listing) == parked['sha256']
    shutil.copyfile(folder/listing,out/listing)
    row['direct_prewarm'] = archived
    row['parked_report_workspaces'] = [parked]
    return set(record['files']), set(record['removed'])


def prepare_mac_reports(out,row,plan,save,producer):
    phase = int(os.environ['HISTORY_PREPARE_PHASE'])
    assert os.uname().sysname in ('Darwin','Linux') and phase in range(9)
    assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip() == row['revision']
    project = row['project_cache']
    identity = dict(case=row['case'],revision=row['revision'],base=row['base'],pin=row['pin'],
                    plan=project['plan_sha256'],plan_artifact=project['plan_artifact'],
                    run=os.environ['GITHUB_RUN_ID'],attempt=os.environ['GITHUB_RUN_ATTEMPT'],
                    controller=os.environ['GITHUB_SHA'],report_index=project['report_candidates']['index'],
                    issuer=project['component_sha256'],os=row['platform'],arch=row['arch'])
    tmp = Path(os.environ['RUNNER_TEMP'])
    before = inventory() if phase < 8 else {}
    inherited, removed = set(), set()
    if phase:
        assert phase == 8 and project['plan_sha256'] == 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f' and row['revision'] == '617fc856ef0185eb310ff707f8e52ffb99702008'
        identity.update(run='48395833089',attempt='1',controller='7c563fd0324d3f70a979e2ffb7984ef6a73aa64a',plan_artifact=16330104779)
        inherited,removed = restore_checkpoint(tmp/'previous-preparation',identity,phase-1,out,row)
        save()
    if phase == 8:
        assert len(row['direct_prewarm']) == 1 + max(b['index'] for b in row['direct_prewarm'])
        assert sum(b['roots'] for b in row['direct_prewarm']) == len(plan['targets'])
        assert not any(os.path.lexists(path) for path in ['tools','Meta/tools-release.json','build/tools-releases'])
        return
    producer(out,row,plan,save)
    after = inventory()
    paths = {name for name, value in after.items() if before.get(name) != value}
    paths.update(inherited.intersection(after))
    removed = (removed | (before.keys() - after.keys())) - after.keys()
    dest = tmp/'next-preparation'
    dest.mkdir()
    packed = dest/'delta.tar.zst'
    write_delta(packed,paths)
    for path in [*out.glob('prewarm-*-direct.log'),out/'generated-report-tools-after-prewarm.json']:
        shutil.copyfile(path, dest/path.name)
    record = dict(identity=identity,stage=phase,files=sorted(paths),removed=sorted(removed),
                  sha256=disk_digest(packed),batches=row['direct_prewarm'],parked=row['parked_report_workspaces'])
    (dest/'checkpoint.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    print('Prepared macOS phase',phase,'batches',len(record['batches']),'delta bytes',packed.stat().st_size,flush=True)
    raise SystemExit(0)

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
    report_sha = 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291'
    tag = provenance['tag'] + '-report'
    repository = 'repos/the-omega-institute/trureturing/'
    release = json.loads(subprocess.check_output(['gh', 'api', repository + 'releases/tags/' + tag]))
    asset, = [a for a in release['assets'] if a['name'] == 'index.json']
    assert release['id'] == 471532189 and release['tag_name'] == tag
    assert asset['id'] == 842618216 and asset['label'] == 'verified-report-index' and asset['digest'] == 'sha256:' + report_sha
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
    assert names and (not sample or names == {sample})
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
        assert set(selected) == {row['shard'] for row in rows} and len(rows)==len(selected)
        assert sum(row['bytes'] for row in rows) == sum(index['shards'][k]['bytes'] for k in selected)
    return receipt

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
        assert [name for batch in batches for name in batch] == plan['targets'] and all(batches)
    collected = row.get('direct_prewarm', [])
    row['direct_prewarm'] = collected
    row['parked_report_workspaces'] = []
    phase = os.environ.get('HISTORY_PREPARE_PHASE')
    begin, end = 0, len(batches)
    if phase is not None:
        assert os.uname().sysname in ('Darwin','Linux')
        begin, end = int(phase)*len(batches)//8, (int(phase)+1)*len(batches)//8
        assert len(collected) == begin
    for i in range(begin,end):
        batch = batches[i]
        with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as folder:
            cwd = Path(folder)
            targets = 'LEAN_TARGETS=' + ' '.join(sorted(set(batch)))
            threads = min(4, os.cpu_count() or 1)
            env = dict(os.environ, FULL_BUILD='0', LEAN_NUM_THREADS=str(threads))
            assert 'STRATALINT_SCOPED_REPORT_DRIVER' not in env
            prepare_log = out / f'prepare-{i}.log'
            row['preparation'] = dict(phase=phase,batch=i,total=len(batch),threads=threads,completed=0)
            save()
            with prepare_log.open('w') as stream:
                for start in range(0,len(batch),256):
                    subset=batch[start:start+256]
                    prepare_targets='LEAN_TARGETS='+' '.join(sorted(subset))
                    print('Starting report prepare',i,start,len(subset),'workers',threads,flush=True)
                    subprocess.run(['make','lean-report-prepare',prepare_targets],env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
                    stream.flush()
                    row['preparation']['completed']=start+len(subset)
                    save()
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
    assert selection['tag'] == 'lean-modules-09fc31286a7ac791a9777f02bca7f1c99af95abd' and selection['producer'] == 'lean-modules-09fc31286a7ac791a9777f02bca7f1c99af95abd'.removeprefix('lean-modules-')
    assert selection['index_digest'] == 'sha256:1fd274bfa63c175763e010834296f0bb38481a6cb843bc75fde3c2fc16bbb657'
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
    provenance['report_candidates'] = stage_report_candidates(binary,plan,provenance)
    save()
    if 'HISTORY_PREPARE_PHASE' in os.environ:
        prepare_mac_reports(out,row,plan,save,produce_current_reports)
    else:
        produce_current_reports(out,row,plan,save)
    assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
    assert not subprocess.check_output(['git','diff','--name-only','HEAD'])

prepare(out,row,save)
started=time.monotonic()
trace_dir=Path(os.environ['RUNNER_TEMP'])/'report-verification-trace'
trace_dir.mkdir()
verifier=trace_dir/'trace-workspace-call'
verifier.write_text('#!/usr/bin/env python3\n"""Time a real verify-scoped child, forwarding its unmodified arguments and output."""\nimport hashlib\nimport json\nimport os\nfrom pathlib import Path\nimport subprocess\nimport sys\nimport time\n\n\ndef main():\n    _, root, entry, report, targets = sys.argv[1:]\n    assert sys.argv[1] == \'--host-root\' and Path(root).resolve() == Path.cwd()\n    assert entry == \'verify-scoped\'\n    workspace = Path(os.environ[\'TRURETURING_RELEASED_REPORT_WORKSPACE\'])\n    assert workspace.is_absolute() and workspace.name == \'trureturing-compiled-judge-runtime\'\n    assert workspace.parent.name == \'0.1.0-alpha.8.pr.236\'\n    sha = Path(report + \'.sha256\').read_text().split()[0]\n    assert len(sha) == 64\n    out = Path(os.environ[\'RUNNER_TEMP\']) / \'fixed-prefetch-result\'\n    root_names = targets.split()\n    start = time.monotonic()\n    with (out / (\'verifier-\' + sha + \'.jsonl\')).open(\'x\', buffering=1) as stream:\n        def record(event, **payload):\n            print(json.dumps(dict(event=event, seconds=time.monotonic()-start, **payload)), file=stream)\n\n        record(\'start\', report_sha256=sha, first=root_names[0], last=root_names[-1],\n               roots=len(root_names), roots_sha256=hashlib.sha256(targets.encode()).hexdigest(),\n               workspace=str(workspace), bytes={suffix or \'report\':Path(report + suffix).stat().st_size\n                   for suffix in (\'\', \'.input.attestation\', \'.provenance.json\', \'.materials.zip\')})\n        environment = dict(os.environ)\n        probe_directory = str(Path(__file__).parent)\n        environment[\'PYTHONPATH\'] = os.pathsep.join(filter(None,(probe_directory,environment.get(\'PYTHONPATH\'))))\n        environment[\'SCOPED_TIMING_PREFIX\'] = str(out / (\'phases-\' + sha))\n        with subprocess.Popen([workspace, *sys.argv[1:]], env=environment, stderr=subprocess.PIPE) as child:\n            for line in child.stderr:\n                record(\'stderr\', text=line.decode(errors=\'replace\').rstrip())\n                sys.stderr.buffer.write(line)\n                sys.stderr.buffer.flush()\n            status = child.wait()\n        record(\'exit\', code=status)\n        return status\n\n\nif __name__ == \'__main__\':\n    raise SystemExit(main())\n')
verifier.chmod(0o755)
(trace_dir/'sitecustomize.py').write_text('"""Event timings for selected already-executing verifier code objects on CPython 3.13."""\nimport os\nimport sys\n\n\ndef enable():\n    import atexit\n    import json\n    from time import monotonic\n    from types import CodeType\n\n    modules = {\n        \'scoped.py\': (\'main\', \'run_entry\', \'Entry.provision\', \'Entry.discover\', \'capture\', \'validate_bundle\'),\n        \'program_inputs.py\': (\'checked_workspace\',),\n        \'compiled_scope.py\': (\'discover_scope\',),\n        \'publication.py\': (\'validated_rows\', \'report_rows\', \'_validate_row\', \'check_origin\'),\n        \'materials.py\': (\'material_identities\',),\n    }\n    stages = {\'main\',\'run_entry\',\'Entry.provision\',\'Entry.discover\',\'capture\',\'validate_bundle\',\n              \'checked_workspace\',\'discover_scope\'}\n    target = open(os.environ[\'SCOPED_TIMING_PREFIX\'] + \'-\' + str(os.getpid()) + \'.jsonl\', \'x\', buffering=1)\n    monitor = sys.monitoring\n    ident = monitor.PROFILER_ID\n    monitor.use_tool_id(ident, \'scoped-report-diagnostic\')\n    events = monitor.events\n    starts, totals = {}, {}\n    def begin(code, offset):\n        now = monotonic()\n        starts[code] = now\n        if code.co_qualname in stages:\n            print(json.dumps([\'begin\', code.co_qualname, now]), file=target)\n    def end(code, offset, returned):\n        now = monotonic()\n        elapsed = now - starts.pop(code, now)\n        name = code.co_qualname\n        count, previous = totals.get(name, (0, 0))\n        totals[name] = (count+1, previous+elapsed)\n        if name in stages:\n            print(json.dumps([\'end\', name, now, elapsed]), file=target)\n        elif name == \'validated_rows\' and (count+1) % 256 == 0:\n            print(json.dumps([\'progress\', now, totals]), file=target)\n    for event in (events.PY_START, events.PY_RESUME):\n        monitor.register_callback(ident, event, begin)\n    for event in (events.PY_YIELD, events.PY_RETURN):\n        monitor.register_callback(ident, event, end)\n    def scan(code, names):\n        if code.co_qualname in names:\n            monitor.set_local_events(ident,code,events.PY_START | events.PY_RESUME | events.PY_YIELD | events.PY_RETURN)\n        for item in code.co_consts:\n            if isinstance(item, CodeType):\n                scan(item, names)\n    def note(event, args):\n        if event == \'exec\':\n            code, = args\n            if isinstance(code, CodeType):\n                name = os.path.basename(code.co_filename)\n                if name in modules and \'lean-inspector\' in code.co_filename:\n                    scan(code, modules[name])\n    sys.addaudithook(note)\n    print(json.dumps([\'boot\', os.path.basename(sys.argv[0]), monotonic()]), file=target)\n    atexit.register(lambda: print(json.dumps([\'finished\',monotonic(),totals]), file=target))\n\n\nif os.environ.get(\'SCOPED_TIMING_PREFIX\') and os.path.basename(sys.argv[0]) in (\'scoped.py\',\'direct_report.py\'):\n    enable()\n')
row['argv'].append('bind_report_workspace=TRURETURING_RELEASED_REPORT_WORKSPACE="$$report_workspace" TRURETURING_ADMISSION_REPORT_WORKSPACE="'+str(verifier)+'"')
row['diagnosis']='Measure original fixed Linux verify-scoped children'
save()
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
