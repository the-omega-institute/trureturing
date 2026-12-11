
def copy_original_report(name, candidate):
    import re
    if not re.fullmatch(r'(?:Reg/)?\.lake/build/lean-inspector/modules/[A-Za-z_][A-Za-z0-9_.]*\.zip(?:\.hash|\.trace)?',name):
        raise ValueError('Invalid report member '+name)
    target=safe_output(name)
    target.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=target.parent,delete=False) as stream:
        with candidate.open('rb') as original:
            shutil.copyfileobj(original,stream)
    Path(stream.name).replace(target)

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


"""Offer cross-revision reports to the released native classifier on the ordinary checkout."""
def stage_previous_reports(out,row,provenance,config):
    import hashlib
    import json
    import os
    import re
    import shutil
    import subprocess
    import tarfile
    from pathlib import Path
    import tempfile

    assert row['case']=='restored_admission' and row['revision']==config['ordinary'] and row['platform']=='Linux' and row['arch']=='aarch64'
    folder=Path(os.environ['RUNNER_TEMP'])/'verified-ordinary-reports'
    checkpoint=json.loads((folder/'checkpoint.json').read_bytes())
    identity=checkpoint['identity']
    assert identity==config['identity'] and checkpoint['stage']==2 and identity['os']=='Linux' and identity['arch']=='aarch64'
    assert identity['issuer']==provenance['component_sha256'] and identity['report_index']==provenance['report_candidates']['index']
    assert provenance['producer']==config['producer'] and provenance['index_digest']==config['index']
    assert [p['sha256'] for p in checkpoint['batches']]==config['batches']
    packed=folder/'delta.tar.zst'
    with packed.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==checkpoint['sha256']
    files=set(checkpoint['files'])
    pattern=re.compile(r'(?:Reg/)?\.lake/build/lean-inspector/modules/([A-Za-z_][A-Za-z0-9_.]*)\.zip\Z')
    selected={}
    destination_names=set()
    changes=set(config['changed'])
    for name in files:
        match=pattern.fullmatch(name)
        if match is None or match[1] in changes:continue
        suffixes=('', '.hash', '.trace')
        if all(name+suffix in files for suffix in suffixes):
            for suffix in suffixes:
                target='.lake/build/lean-inspector/report-candidates/'+match[1]+'.zip'+suffix
                assert target not in destination_names
                destination_names.add(target)
                selected[name+suffix]=target
    compiler={name:name for name in files if name.startswith(('.lake/build/lib/lean/', '.lake/build/ir/', '.lake/build/reg/lib/lean/', '.lake/build/reg/ir/'))}
    assert len(compiler)==7792
    assert hashlib.sha256(('\n'.join(sorted(compiler))+'\n').encode()).hexdigest()=='145da2aff2d7fd1b87284f7760d1b57633476f38291a1bef666b40e2a3aab005'
    assert not (set(compiler) & set(selected))
    wanted=dict(selected)
    assert len(wanted)>3*6000 and len(wanted)%3==0
    wanted.update(compiler)
    with subprocess.Popen(['zstd','-q','-dc',packed],stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout,mode='r|') as archive:
            for member in archive:
                if member.name not in wanted:continue
                assert member.isreg()
                dest=safe_output(wanted.pop(member.name))
                dest.parent.mkdir(exist_ok=True,parents=True)
                with tempfile.NamedTemporaryFile(dir=dest.parent,delete=False) as target:
                    shutil.copyfileobj(archive.extractfile(member),target)
                Path(target.name).replace(dest)
                if member.name in selected:
                    copy_original_report(member.name,dest)
                if member.name in compiler:
                    dest.chmod(member.mode & 0o777)
                    os.utime(dest,(member.mtime,member.mtime))
        while process.stdout.read(1024*1024):pass
        assert process.wait()==0 and not wanted
    packed.unlink()
    row['same_source_compiler']={'source': 'd84253df11c347a685e2225156e37dfe0f3695cf', 'asset': 16474072872, 'delta': 'c2e70cfd5a4b0d797b36d5cfb0c90d227f5ff5e7c39224444e657d866a1b2893', 'path_digest': '145da2aff2d7fd1b87284f7760d1b57633476f38291a1bef666b40e2a3aab005', 'roots': {'.lake/build/lib/lean/': 3753, '.lake/build/ir/': 1911, '.lake/build/reg/lib/lean/': 1330, '.lake/build/reg/ir/': 798}, 'oleans': 903, 'supported': [137, 41, 88, 0, 0, 0, 0, 0]}
    row['ordinary_report_inputs']=dict(id=config['asset'],digest=config['digest'],fixed=identity['revision'],
         modules=len(selected)//3,excluded=len(config['changed']),ordinary=row['revision'],producer=provenance['producer'],
         fixed_plan=identity['plan'],ordinary_plan=provenance['plan_sha256'],index=provenance['report_candidates']['index'],
         paths_sha256=hashlib.sha256(('\n'.join(sorted(selected))+'\n').encode()).hexdigest())
    print('Rechecking earlier ordinary reports with the ordinary native classifier',row['ordinary_report_inputs'],flush=True)

    assert row['ordinary_report_inputs']['modules']==10534 and row['ordinary_report_inputs']['paths_sha256']=='154595b2ac6b8fe695c83972806176678936f98919a8901f8e213b1a820a9115'


def stage_fetched_batch(row, project, phase, config):
    """Offer only the report triplets for this batch to the installed classifier."""
    import re
    root = Path(os.environ['RUNNER_TEMP']) / ('independent-batch-'+str(phase))
    record = json.loads((root / 'checkpoint.json').read_bytes())
    expected = config[phase]
    assert row['arch'] == 'aarch64' and row['platform'] == 'Linux'
    assert record['batch'] == phase and record['exit'] == 0
    assert record['pin'] == row['pin'] and record['plan'] == project['plan_sha256']
    assert record['index'] == project['report_candidates']['index']
    assert record['case'] == 'admission' and record['revision'] == expected['revision']
    assert (record['run'], record['controller'], record['attempt']) == (expected['run'], expected['head'], '1')
    assert record['selection']['roots_sha256'] == expected['roots_sha256']
    assert record['sha256'] == disk_digest(root/'delta.tar.zst') == expected['delta']
    assert record['report_sha256'] == disk_digest(root/'scoped-report.json') == expected['report']
    assert record['log_sha256'] == disk_digest(root/'scoped-direct.log') == expected['log']
    names=set(record['files'])
    assert len(names) == len(record['files']) == 3 * expected['modules']
    sources={}
    modules=set()
    for name in names:
        if not name.endswith('.zip'):
            continue
        match = re.fullmatch(r'(?:Reg/)?\.lake/build/lean-inspector/modules/([A-Za-z_][A-Za-z0-9_.]*)\.zip', name)
        assert match and match[1] not in modules
        modules.add(match[1])
        candidate = '.lake/build/lean-inspector/report-candidates/' + match[1] + '.zip'
        for suffix in ('', '.hash', '.trace'):
            sources[name + suffix] = safe_output(candidate + suffix)
    assert set(sources) == names and len(modules) == expected['modules']
    assert hashlib.sha256(('\n'.join(sorted(modules))+'\n').encode()).hexdigest() == expected['module_digest']
    with subprocess.Popen(['zstd','-q','-dc',root/'delta.tar.zst'], stdout=subprocess.PIPE) as decoder:
        with tarfile.open(fileobj=decoder.stdout, mode='r|') as archive:
            for member in archive:
                assert member.isreg()
                dest = sources.pop(member.name)
                dest.parent.mkdir(parents=True,exist_ok=True)
                with dest.open('wb') as stream:
                    shutil.copyfileobj(archive.extractfile(member),stream)
                copy_original_report(member.name,dest)
        while decoder.stdout.read(1024 * 1024):
            pass
        assert decoder.wait() == 0 and not sources
    (root/'delta.tar.zst').unlink()
    print('ORDINARY_INDEPENDENT_INPUT '+json.dumps(dict(phase=phase, artifact=expected['asset'],
          modules=len(modules), report=expected['report'], roots=expected['roots_sha256']),sort_keys=True), flush=True)


def use_reference_reports(out,row,plan,save,earlier,batches,checkpoint):
    project=row['project_cache']
    assert row['case']=='restored_admission' and row['platform']=='Linux' and row['arch']=='aarch64'
    assert row['revision']==earlier['ordinary'] and plan['targets']
    inputs=Path(os.environ['RUNNER_TEMP'])
    record=json.loads((inputs/'verified-ordinary-reports/checkpoint.json').read_bytes())
    assert record['stage']==2 and record['identity']==earlier['identity'] and record['batches']==earlier['records']
    assert disk_digest(inputs/'verified-ordinary-reports/delta.tar.zst')==checkpoint['delta']
    stage_previous_reports(out,row,project,earlier)
    references=[]
    for number,entry in enumerate(record['batches']):
        assert entry['index']==number and entry['exit']==0
        name='prewarm-'+str(number)+'-direct.log'
        src=inputs/'verified-ordinary-reports'/name
        assert disk_digest(src)==entry['log_sha256']
        shutil.copyfile(src,out/name)
        references.append(entry)
    for number,config in sorted(batches.items()):
        folder=inputs/('independent-batch-'+str(number))
        stage_fetched_batch(row,project,number,batches)
        data=json.loads((folder/'checkpoint.json').read_bytes())
        report=json.loads((folder/'scoped-report.json').read_bytes())
        observed={m['module'] for m in report['modules']}
        assert len(report['modules'])==len(observed)>0
        src=folder/'scoped-direct.log'
        assert disk_digest(src)==config['log']
        shutil.copyfile(src,out/('prewarm-'+str(number)+'-direct.log'))
        references.append(dict(index=number,driver='direct',roots=data['selection']['roots'],exit=data['exit'],modules=len(observed),
                               sha256=data['report_sha256'],log_sha256=data['log_sha256']))
    assert [r['index'] for r in references]==list(range(8))
    assert sum(r['roots'] for r in references)==len(plan['targets'])==7301
    row['direct_prewarm']=references
    row['original_report_members']={'first':3*row['ordinary_report_inputs']['modules'],'later':{str(n):3*cfg['modules'] for n,cfg in batches.items()}}
    row['portable_report_inputs']={'earlier':checkpoint,'batches':{str(n):cfg['asset'] for n,cfg in batches.items()}}
    row['parked_report_workspaces']=[park_report_workspace(out,'after-prewarm')]
    save()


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
        use_reference_reports(out,row,plan,save,{'ordinary': 'd84253df11c347a685e2225156e37dfe0f3695cf', 'asset': 16474072872, 'digest': 'sha256:9345dde99f9e9d84e0e73f6cf307fc67dbac15a681824a865994d9ddf12522ca', 'identity': {'case': 'restored_admission', 'revision': 'd84253df11c347a685e2225156e37dfe0f3695cf', 'base': '2f945e7926e9d7c2263f3690c56fe4a70d03b8a2', 'pin': {'version': 'v0.1.1-pr.164.391.g96d80f5096c1', 'sha256': 'c11368ef8ac46a73a0f98a72e84e35a8f3561ae8451c3841fe86dfddc13d9191', 'source_sha': '96d80f5096c1b6a360b6e944fea832152b8a0a3f', 'previous_pin': '6a2b7fff58335302f52c53b37d8e9e8e523a782b'}, 'plan': '1af753b289f040bb45d3ed37478c67eaee186af371ea87603bd8fcec97008c77', 'plan_artifact': 16448425872, 'run': '48630913602', 'attempt': '1', 'controller': 'ca6f2d89d5ecc73faefd6784ad4d1fe3dd956d66', 'report_index': 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291', 'issuer': 'e7b5e7adfdf85a2d2261047f64a7db90a75a1dcb530fb002752968d51ba0f5b5', 'os': 'Linux', 'arch': 'aarch64'}, 'records': [{'index': 0, 'driver': 'direct', 'roots': 1060, 'exit': 0, 'seconds': 3139.0267921289997, 'modules': 4315, 'sha256': '319c4c6b1d3f54e221c4a9ce53f2ce71171d3f70c56e09e9c8f333e46495b003', 'work': {'discover/': 4182, 'reuse/staged': 3930, 'cache-miss/': 385, 'extraction-window/': 4, 'extract/': 385, 'assess/': 137}, 'log_sha256': 'f00b9d2d0a17a99a41c8f39174656d168226dbe7a56ac69530bd5bdd0e66430a', 'extracted': 385}, {'index': 1, 'driver': 'direct', 'roots': 1014, 'exit': 0, 'seconds': 410.91832090799994, 'modules': 4596, 'sha256': '002fafea09bc8f71477dc7822097c6aed1f596a0c1af06bdc7953d7c7e046671', 'work': {'discover/': 2773, 'reuse/live': 1392, 'reuse/staged': 3105, 'cache-miss/': 99, 'extraction-window/': 1, 'extract/': 99, 'assess/': 40}, 'log_sha256': '19553cc0fcaebdaaed57ad664a9bd8c7e64faa0fdbd0404a2e397265324569e9', 'extracted': 99}, {'index': 2, 'driver': 'direct', 'roots': 937, 'exit': 0, 'seconds': 228.0004064269997, 'modules': 3325, 'sha256': '4e2a6829f00c508a95784e7dd05b631feea702eeb8e19e1a8fd26b03d0f6562e', 'work': {'discover/': 2759, 'reuse/live': 310, 'reuse/staged': 2589, 'cache-miss/': 426, 'extraction-window/': 5, 'extract/': 426, 'assess/': 88}, 'log_sha256': 'ffe4c72daac7773b3499cf73ae523006d3cedf6fc0cbc618c90db9fdd7751060', 'extracted': 426}], 'batches': ['319c4c6b1d3f54e221c4a9ce53f2ce71171d3f70c56e09e9c8f333e46495b003', '002fafea09bc8f71477dc7822097c6aed1f596a0c1af06bdc7953d7c7e046671', '4e2a6829f00c508a95784e7dd05b631feea702eeb8e19e1a8fd26b03d0f6562e'], 'changed': [], 'producer': '09fc31286a7ac791a9777f02bca7f1c99af95abd', 'index': 'sha256:1fd274bfa63c175763e010834296f0bb38481a6cb843bc75fde3c2fc16bbb657'},{3: {'run': '48689990118', 'head': '7e52fb22d081647aac39a4f7269b35782f2a0131', 'asset': 16481325678, 'digest': 'sha256:34d55c1725c7f7b7696bc143838a79d61268ff24062edebfefc7990b713314db', 'revision': 'b1214d0cc744a43aa1c485768cb336e68d9c344c', 'delta': '32d48b1e7066889e3f85d6437a99ae6ee25f756aedb7c95ef956f0658b0af809', 'report': 'c384f9ff39326fd7cd66e72f4a0a263d5ade4873e8c5fb7e983e87a31101ec64', 'log': '03ae1d1bdb47fcc62273ca918ca8b4da3f24a0c23e232b856774afce5731244f', 'roots_sha256': '77c54af9fb23d1993eb4fe8590986823ef9ff642103309e5e27de1b50df54701', 'modules': 4464, 'module_digest': 'b977bbeab3b49398836f61a356aa5b486756c708d4e47691cf26cd6a0aa4de86'}, 4: {'run': '48689990118', 'head': '7e52fb22d081647aac39a4f7269b35782f2a0131', 'asset': 16479116980, 'digest': 'sha256:bd19a26faf608247522fbf1224266705bacfaeb4b90dc0be73abbab7835be5d4', 'revision': 'b1214d0cc744a43aa1c485768cb336e68d9c344c', 'delta': '0a4864bf7441e8b2bd72287780470179eac02619e3953d2b240b7e3c84f27207', 'report': 'd9876d90128fb3fcf31fb3fdd1795409a31127d93270745917c936dcfb5a2497', 'log': '56a14c097bdb777fb5fd4642c23be2171c2500cdf81b5918b44747ab571d076c', 'roots_sha256': '302a602ec06430d944da4a63e60e3bf621ecf9837205c8548c753728a5972524', 'modules': 3562, 'module_digest': 'a16f3ed8e17cbb084c48d31a68138089c8bf03671abcab6e5ba0883f970bc299'}, 5: {'run': '48689990118', 'head': '7e52fb22d081647aac39a4f7269b35782f2a0131', 'asset': 16480205562, 'digest': 'sha256:7ab9376e7d2a76ab3b2c0e2778446278861e72c31baeab1f322b98a53be96070', 'revision': 'b1214d0cc744a43aa1c485768cb336e68d9c344c', 'delta': 'bada25e10b619a29b356668a760338473bc22c0efe774656566e2ed24cbcf49b', 'report': '22afe116f420ddac421d0e6dfbf47cf870b93bbc09ea6d94373e2a4ebdd1debb', 'log': '73b2d50f27b4334eba28efd611f98331e520f8d19f64bd754c256fb782534124', 'roots_sha256': 'dd4b188e29427cd21b72eb1e4c7acceb265e2cb541c2d69b32e2a8bf2470cc09', 'modules': 3525, 'module_digest': '1f52bd174668099c8695171a4419313e1ac8606b5e813ae77cc5848e73ca48f5'}, 6: {'run': '48689990118', 'head': '7e52fb22d081647aac39a4f7269b35782f2a0131', 'asset': 16476614617, 'digest': 'sha256:152f841d9a3840f04247bcfb83cb722ad86a2e57f36f3f4a1f10d21c72ffd504', 'revision': 'b1214d0cc744a43aa1c485768cb336e68d9c344c', 'delta': '7f7236eeaa8026f3586983175b9f15f1a61ae1ac8505584858469d8b83424665', 'report': 'caf2f7988e5a61164cd68fef9a5ccadb392a6f6b007fe7888defac1d13a44a08', 'log': '217d0ccc9b62c11b60e37042d2781c010a19f045fb3a5f3f7752ec04892945ed', 'roots_sha256': 'f7529619b08dcdb280ce1e21919db6da4a6f5013bd98104347e3d42b5ca54166', 'modules': 2592, 'module_digest': '658b4800c79ed399596ff13e07a9f52ff91d2474316deacc7f03640dde6116d3'}, 7: {'run': '48689990118', 'head': '7e52fb22d081647aac39a4f7269b35782f2a0131', 'asset': 16478840701, 'digest': 'sha256:3ef2737820d40b7cb790b9e24ba6061c60b5d98d2b7d60522837bd8677417bca', 'revision': 'b1214d0cc744a43aa1c485768cb336e68d9c344c', 'delta': 'bc222132cdde7eb1386f064e8cb44612bafa6a110f21f9ccb0d2b1524b25fd69', 'report': '303387c518f3c9bf93655c5998abfd9637657f85f4fb312274d37d6bdfa056bf', 'log': '72902dda60eab03141c38500cd3ebf2e0deb3adcd4ad14e7a0d3855af1839eca', 'roots_sha256': '4d89291f5aa56e9ed21a2b80e2b671a54e34a85eaf02bd9d486f4ce8d84716af', 'modules': 2897, 'module_digest': '56debb7a7f1be7ac5d91482d21621f6f66d8c5af27fa685b18b558a3b6c70562'}},{'asset': 16474072872, 'digest': 'sha256:9345dde99f9e9d84e0e73f6cf307fc67dbac15a681824a865994d9ddf12522ca', 'delta': 'c2e70cfd5a4b0d797b36d5cfb0c90d227f5ff5e7c39224444e657d866a1b2893'})
    else:
        produce_current_reports(out,row,plan,save)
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
        if value.startswith(('CI_','LEAN_INSPECTOR_AGGREGATE ','SCOPED_LEAN_REPORT ','COLD_BUILD_REFUSED','INFRASTRUCTURE_FAILURE','LEAN_CACHE ','make: ***','error:')):
            print(value[:1150],flush=True);save()
    row['exit']=child.wait();signal.alarm(0)
archive=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
row.update(seconds=round(time.monotonic()-started,2),after=sha(archive) if archive.is_file() else None,log_sha256=sha(out/'make.log'),tools=Path('tools').exists(),stamp=Path('tools/.release-sha256').read_text().strip() if Path('tools/.release-sha256').exists() else None)
save()
assert not row['timed_out'] and not git('diff','--name-only','HEAD')

assert row['exit']==0, row['exit']
