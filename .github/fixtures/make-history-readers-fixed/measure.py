def restore_verified_fixed_range(row,plan,batch,inputs,proof):
    tmp=Path(os.environ['RUNNER_TEMP'])/'completed-fixed-native'
    old=json.loads((tmp/'manifest.json').read_bytes())
    identity=fixed_batch_identity(row,plan,batch)
    assert old['identity']==dict(identity,head=proof['head'],run=str(proof['run']),attempt='1')
    assert old['first_half']==proof['first_half'] and old['inputs']==[v['id'] for v in inputs]
    assert old['cursor']==proof['cursor'] and old['payload']==proof['payload']==disk_digest(tmp/'outputs.tar.zst')
    assert old['log']==proof['log']==disk_digest(tmp/'prepare.log')
    assert len(old['files'])==len(set(old['files']))==proof['files']
    apply_delta(tmp/'outputs.tar.zst',old['files'])
    return old['cursor']

def complete_verified_batch(row,plan,batch,inputs,proof):
    inherited_native_parts(row,plan,batch,inputs)
    before=inventory()
    cursor=restore_verified_fixed_range(row,plan,batch,inputs,proof)
    roots=fixed_report_groups(plan)[batch]
    assert cursor==len(roots)
    dest=Path(os.environ['RUNNER_TEMP'])/'prepared-native-batch'
    dest.mkdir()
    argv=['make','lean-report-prepare','LEAN_TARGETS='+' '.join(roots)]
    with (dest/'prepare.log').open('wb') as log:
        proc=subprocess.run(argv,env=os.environ|dict(FULL_BUILD='0',LEAN_NUM_THREADS=str(min(4,os.cpu_count() or 1))),stdout=log,stderr=subprocess.STDOUT,check=True)
    files=sorted(n for n,v in inventory().items() if v!=before.get(n))
    packed=dest/'outputs.tar.zst'
    write_delta(packed,files)
    record=dict(identity=fixed_batch_identity(row,plan,batch),files=files,payload=disk_digest(packed),
                log=disk_digest(dest/'prepare.log'),reassembly=dict(first_half=proof['first_half'],prior=proof['id'],
                inherited=[v['id'] for v in inputs],argv=argv,exit=proc.returncode))
    (dest/'manifest.json').write_text(json.dumps(record,separators=(',',':')))

def restore_fixed_half(row, plan, batch, inputs, proof):
    from zipfile import ZipFile
    identity=fixed_batch_identity(row,plan,batch)
    expected=dict(identity,head=proof['head'],run=str(proof['run']),attempt='1')
    group=fixed_report_groups(plan)[batch]
    half_count=(len(group)+1)//2
    source=Path(os.environ['RUNNER_TEMP'])/'completed-fixed-native'
    record=json.loads((source/'manifest.json').read_bytes())
    assert record['identity']==dict(parent=expected,segment=0,count=half_count,
        roots=hashlib.sha256(('\n'.join(group[:half_count])+'\n').encode()).hexdigest(),inherited=[v['id'] for v in inputs])
    assert record['payload']==proof['payload']==disk_digest(source/'outputs.tar.zst')
    assert record['log']==proof['log']==disk_digest(source/'prepare.log')
    assert len(record['files'])==len(set(record['files']))==proof['files']
    apply_delta(source/'outputs.tar.zst',record['files'])
    return half_count


def advance_fixed_native(row,plan,batch,inputs,proof):
    from time import monotonic
    assert row['case']=='restored_scribe'
    roots=fixed_report_groups(plan)[batch]
    inherited_native_parts(row,plan,batch,inputs)
    before=inventory()
    cursor=restore_verified_fixed_range(row,plan,batch,inputs,proof)
    dest=Path(os.environ['RUNNER_TEMP'])/'prepared-native-batch'
    dest.mkdir()
    first=cursor
    steps=[]
    started=monotonic()
    while cursor<len(roots) and monotonic()-started<3*3600:
        end=min(cursor+(4 if not steps else 32),len(roots))
        arg='LEAN_TARGETS='+' '.join(roots[cursor:end])
        with (dest/'prepare.log').open('ab') as log:
            status=subprocess.run(['gtimeout','--kill-after=30s','75m','make','lean-report-prepare',arg],
                env=os.environ|dict(FULL_BUILD='0',LEAN_NUM_THREADS=str(min(4,os.cpu_count() or 1))),stdout=log,stderr=subprocess.STDOUT).returncode
        if status:
            print('FIXED_NATIVE_PREPARATION_STOP',cursor,status,flush=True)
            break
        files=sorted(n for n,v in inventory().items() if v!=before.get(n))
        packed=dest/'outputs.tar.zst'
        scratch=dest.parent/'next-fixed-native.zst'
        write_delta(scratch,files)
        scratch.replace(packed)
        identity=fixed_batch_identity(row,plan,batch)
        steps.append(dict(start=cursor,end=end,roots=hashlib.sha256(('\n'.join(roots[cursor:end])+'\n').encode()).hexdigest()))
        record=dict(identity=identity,initial=first,cursor=end,first_half=proof['first_half'],inputs=[x['id'] for x in inputs],steps=steps,
                    files=files,payload=disk_digest(packed),log=disk_digest(dest/'prepare.log'))
        (dest/'manifest.json').write_text(json.dumps(record,separators=(',',':')))
        shutil.copyfile(dest/'prepare.log',dest/'completed.log')
        print('FIXED_NATIVE_PREPARATION_FINISHED',end,len(roots),len(files),flush=True)
        cursor=end
    if steps:
        (dest/'completed.log').replace(dest/'prepare.log')
    assert steps,'no additional fixed native preparation roots completed'

def inherited_native_parts(row,plan,index,receipts):
    from zipfile import ZipFile
    tmp=Path(os.environ['RUNNER_TEMP'])
    api='repos/'+os.environ['GITHUB_REPOSITORY']+'/actions'
    seen=set()
    for proof in receipts:
        x=proof['identity'];batch=x['batch']
        assert x['source']==row['revision'] and x['base']==row['base'] and x['case']==row['case']
        assert batch!=index and batch not in seen
        seen.add(batch)
        assert x['plan']==row['project_cache']['plan_sha256'] and x['system']==row['platform']=='Darwin' and x['arch']==row['arch']=='arm64'
        group=fixed_report_groups(plan)[batch]
        assert x['count']==len(group) and x['roots']==hashlib.sha256(('\n'.join(group)+'\n').encode()).hexdigest()
        url=api+'/artifacts/'+str(proof['id'])
        asset=json.loads(subprocess.check_output(['gh','api',url]))
        assert not asset['expired'] and asset['id']==proof['id'] and asset['name']=='fixed-native-input-'+str(batch)
        assert asset['workflow_run']['id']==int(x['run']) and asset['workflow_run']['head_sha']==x['head']
        assert asset['digest']==proof['digest'] and asset['size_in_bytes']==proof['size']
        archive=tmp/'reused-native-part.zip'
        with archive.open('wb') as sink:subprocess.run(['gh','api','--allow-escape-sequences',url+'/zip'],stdout=sink,check=True)
        assert 'sha256:'+disk_digest(archive)==asset['digest']
        packed=tmp/'reused-native-data.tar.zst'
        with ZipFile(archive) as package:
            record=json.loads(package.read('manifest.json'))
            assert record['identity']==x and record['payload']==proof['payload'] and len(record['files'])==proof['files']
            assert hashlib.sha256(package.read('prepare.log')).hexdigest()==record['log']
            with package.open('outputs.tar.zst') as src,packed.open('wb') as sink:shutil.copyfileobj(src,sink)
        assert disk_digest(packed)==record['payload']
        apply_delta(packed,record['files'])
        packed.unlink();archive.unlink()
        print('DARWIN_NATIVE_INPUT',batch,asset['id'],len(record['files']),flush=True)

def fixed_native_segment(row,plan,index,half,receipts):
    assert half in (0,1)
    folder=Path(os.environ['RUNNER_TEMP'])/'prepared-native-batch'
    folder.mkdir()
    identity=fixed_batch_identity(row,plan,index)
    all_roots=fixed_report_groups(plan)[index]
    cut=(len(all_roots)+1)//2
    parts=[all_roots[:cut],all_roots[cut:]]
    assert all(parts) and parts[0]+parts[1]==all_roots
    targets=parts[half]
    inherited_native_parts(row,plan,index,receipts)
    before=inventory()
    argv=['make','lean-report-prepare','LEAN_TARGETS='+' '.join(targets)]
    env=dict(os.environ,FULL_BUILD='0',LEAN_NUM_THREADS=str(min(4,os.cpu_count() or 1)))
    with (folder/'prepare.log').open('wb') as log:subprocess.run(argv,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    after=inventory()
    files=sorted(n for n,v in after.items() if v!=before.get(n))
    packed=folder/'outputs.tar.zst'
    write_delta(packed,files)
    child=dict(parent=identity,segment=half,count=len(targets),roots=hashlib.sha256(('\n'.join(targets)+'\n').encode()).hexdigest(),inherited=[p['id'] for p in receipts])
    record=dict(identity=child,files=files,payload=disk_digest(packed),log=disk_digest(folder/'prepare.log'))
    (folder/'manifest.json').write_text(json.dumps(record)+'\n')
    print('DARWIN_NATIVE_SEGMENT',index,half,len(targets),len(files),flush=True)


def fixed_report_groups(plan):
    result = [[]]
    used = 0
    for target in plan['targets']:
        n = len(target) + 1
        if used + n > 60000:
            result.append([])
            used = 0
        result[-1].append(target)
        used += n
    assert len(result) == 8 and sum(map(len,result)) == 7143
    return result

def fixed_batch_identity(row, plan, index):
    targets = fixed_report_groups(plan)[index]
    return dict(source=row['revision'], case=row['case'], base=row['base'], plan=row['project_cache']['plan_sha256'],
                head=os.environ['GITHUB_SHA'], run=os.environ['GITHUB_RUN_ID'], attempt=os.environ['GITHUB_RUN_ATTEMPT'],
                system=row['platform'], arch=row['arch'], batch=index, count=len(targets),
                roots=hashlib.sha256(('\n'.join(targets)+'\n').encode()).hexdigest())

def fixed_native_part(row, plan, index):
    out = Path(os.environ['RUNNER_TEMP'])/'prepared-native-batch'
    out.mkdir()
    identity = fixed_batch_identity(row,plan,index)
    assert identity['system']=='Darwin' and identity['arch']=='arm64'
    before = inventory()
    targets = fixed_report_groups(plan)[index]
    with (out/'prepare.log').open('wb') as log:
        command=['make','lean-report-prepare','LEAN_TARGETS='+' '.join(targets)]
        env=dict(os.environ,FULL_BUILD='0',LEAN_NUM_THREADS=str(min(4,os.cpu_count() or 1)))
        job=subprocess.run(command,env=env,stdout=log,stderr=subprocess.STDOUT)
    if job.returncode:
        print((out/'prepare.log').read_text(errors='replace')[-1500:],flush=True)
        job.check_returncode()
    after=inventory()
    changed=sorted(name for name,value in after.items() if value!=before.get(name))
    print('MAC_NATIVE_PREPARED', index, len(targets), len(changed), flush=True)
    packed=out/'outputs.tar.zst'
    write_delta(packed,changed)
    record=dict(identity=identity, files=changed, payload=disk_digest(packed), log=disk_digest(out/'prepare.log'))
    (out/'manifest.json').write_text(json.dumps(record)+'\n')

def install_fixed_native_parts(row, plan):
    from zipfile import ZipFile
    tmp = Path(os.environ['RUNNER_TEMP'])
    repository=os.environ['GITHUB_REPOSITORY']
    endpoint='repos/'+repository+'/actions'
    listing=json.loads(subprocess.check_output(['gh','api',endpoint+'/runs/'+os.environ['GITHUB_RUN_ID']+'/artifacts?per_page=100']))['artifacts']
    receipts=[]
    for index in range(8):
        identity=fixed_batch_identity(row,plan,index)
        asset,=[a for a in listing if a['name']=='fixed-native-input-'+str(index)]
        assert not asset['expired'] and asset['workflow_run']['head_sha']==identity['head']
        assert asset['workflow_run']['id']==int(identity['run'])
        file=tmp/'single-native-batch.zip'
        with file.open('wb') as sink:
            subprocess.run(['gh','api','--allow-escape-sequences',endpoint+'/artifacts/'+str(asset['id'])+'/zip'],stdout=sink,check=True)
        assert 'sha256:'+disk_digest(file)==asset['digest']
        with ZipFile(file) as package:
            proof=json.loads(package.read('manifest.json'))
            assert proof['identity']==identity and hashlib.sha256(package.read('prepare.log')).hexdigest()==proof['log']
            target=tmp/'single-native-delta.tar.zst'
            with package.open('outputs.tar.zst') as source,target.open('wb') as sink:
                shutil.copyfileobj(source,sink)
        file.unlink()
        assert disk_digest(target)==proof['payload']
        apply_delta(target,proof['files'])
        target.unlink()
        receipts.append(dict(batch=index,asset=asset['id'],zip=asset['digest'],payload=proof['payload'],files=len(proof['files']),roots=identity['roots']))
        print('MAC_NATIVE_RESTORED',index,asset['id'],len(proof['files']),flush=True)
    row['darwin_native_batches']=receipts


def prepare_mathlib_archive(out,row):
    import re
    assert row['platform']=='Darwin' and row['arch']=='arm64'
    manifest=json.loads(Path('lake-manifest.json').read_bytes())
    package,=[item for item in manifest['packages'] if item['name']=='mathlib']
    dependency=Path(manifest['packagesDir'])/'mathlib'
    actual=subprocess.check_output(['git','-C',dependency,'rev-parse','HEAD'],text=True).strip()
    assert actual==package['rev']==row['mathlib_cache']['source']
    assert actual=='56a005855ea17e0b0958f73ec801ae140b0a1679'
    modules=set()
    files=subprocess.check_output(['git','ls-files','-z','--','D5','Reg']).split(b'\0')
    pattern=re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]*)',re.M)
    for raw in files:
        if raw.endswith(b'.lean'):
            for statement in pattern.findall(Path(os.fsdecode(raw)).read_text()):
                modules.update(re.findall(r'\bArchive(?:\.[A-Za-z0-9_]+)+',statement.split('--')[0]))
    missing='Archive.Sensitivity'
    modules.add(missing)
    roots=sorted(m for m in modules if (dependency/Path(*m.split('.')).with_suffix('.lean')).is_file())
    assert missing in roots
    source=dependency/Path(*missing.split('.')).with_suffix('.lean')
    log=out/'native-mathlib-archive.log'
    with log.open('w') as stream:
        proc=subprocess.run(['lake','build',*['+'+name+':olean' for name in roots]],stdout=stream,stderr=subprocess.STDOUT)
    if proc.returncode:
        print(log.read_text(errors='replace')[-2600:],flush=True)
        proc.check_returncode()
    lib=dependency/'.lake/build/lib/lean'
    for name in roots:
        module=lib/Path(*name.split('.'))
        assert module.with_suffix('.olean').is_file() and module.with_suffix('.trace').is_file()
    row['mathlib_archive_inputs']=dict(source=actual,target=missing,modules=roots,
                                         source_sha256=disk_digest(source),log_sha256=disk_digest(log))


def prepare_omega_inputs(out,row):
    import re
    assert row['platform']=='Darwin' and row['arch']=='arm64'
    manifest=json.loads(Path('lake-manifest.json').read_bytes())
    package,=[item for item in manifest['packages'] if item['name']=='omegamath']
    dependency=Path(manifest.get('packagesDir','.lake/packages'))/'omegamath'
    assert subprocess.check_output(['git','-C',dependency,'rev-parse','HEAD'],text=True).strip()==package['rev']
    files=subprocess.check_output(['git','ls-files','-z','--','D5','Reg']).split(b'\0')
    imports=set()
    needle=re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Omega[A-Za-z0-9_.]+)\b',re.M)
    for raw in files:
        if raw.endswith(b'.lean'):
            imports.update(needle.findall(Path(os.fsdecode(raw)).read_text()))
    missing='OmegaMath.Arithmetic.CompactFloor'
    imports.add(missing)
    roots=sorted(name for name in imports if (dependency/'src'/Path(*name.split('.')).with_suffix('.lean')).is_file())
    assert missing in roots and roots
    log=out/'native-omega.log'
    with log.open('w') as stream:
        command=['lake','build',*['+'+name+':olean' for name in roots]]
        result=subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text(errors='replace')[-3000:],flush=True)
        result.check_returncode()
    root=dependency/'.lake/build/lib/lean'
    assert all((root/Path(*n.split('.')).with_suffix('.olean')).is_file() and
               (root/Path(*n.split('.')).with_suffix('.trace')).is_file() for n in roots)
    row['native_omega']=dict(source=package['rev'],target=missing,modules=roots,log_sha256=disk_digest(log))
    print('Prepared pinned OmegaMath dependency',package['rev'],len(roots),flush=True)

"""Read the published report archives from the same Lean checkout on the other ARM runner."""
import re


def restore_report_triplets(out, row, folder, expected):
    assert row["platform"] == "Darwin" and row["arch"] == "arm64"
    checkpoint = json.loads((folder / "checkpoint.json").read_bytes())
    origin = checkpoint["identity"]
    assert origin == expected["identity"] and checkpoint["stage"] == 7
    assert origin["base"] == row["base"] and origin["pin"] == row["pin"]
    assert origin["revision"] == row["revision"]
    assert origin["plan"] == row["project_cache"]["plan_sha256"]
    assert origin["report_index"] == row["project_cache"]["report_candidates"]["index"]
    assert [batch["sha256"] for batch in checkpoint["batches"]] == expected["reports"]
    packed = folder / "delta.tar.zst"
    assert disk_digest(packed) == checkpoint["sha256"] and not checkpoint["removed"]
    pattern = re.compile(r"(?:Reg/)?\.lake/build/lean-inspector/modules/[^/]+\.zip(?:\.hash|\.trace)?\Z")
    paths = {path for path in checkpoint["files"] if pattern.fullmatch(path)}
    suffixes = ("", ".hash", ".trace")
    bundles = {path for path in paths if path.endswith(".zip") and all(path + suffix in paths for suffix in suffixes)}
    selected = {base + suffix for base in bundles for suffix in suffixes}
    report_files = sorted(selected)
    roots = ('.lake/build/lib/lean/D5/', '.lake/build/reg/lib/lean/Reg/')
    suffixes = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
    interfaces = {path for path in checkpoint['files'] if path.startswith(roots) and path.endswith(suffixes)}
    missing_file = '.lake/build/reg/lib/lean/Reg/D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic.olean'
    assert missing_file in interfaces
    assert len(interfaces) > 0 and all(safe_output(path).suffix not in ('.so','.dylib','.o') for path in interfaces)
    checkpoint_files = set(checkpoint['files'])
    stems = {path.removesuffix('.olean') for path in interfaces if path.endswith('.olean')}
    # Read the native classifier's full compiler provenance from the same source and batch as each extra interface.
    traces = {stem+'.trace' for stem in stems if stem+'.trace' in checkpoint_files}
    assert '.lake/build/reg/lib/lean/Reg/D5/S3/Analytic/WalshVarianceTradeoff.trace' in traces
    # Other compiler traces can come from the installed published cache. Never replace those without their interface.
    input_hashes = {path+'.hash' for path in interfaces if path+'.hash' in checkpoint_files}
    row['compiler_trace_inputs'] = dict(count=len(traces), hashes=len(input_hashes), missing='.lake/build/reg/lib/lean/Reg/D5/S3/Analytic/WalshVarianceTradeoff.trace',
        paths_sha256=hashlib.sha256(('\n'.join(sorted(traces | input_hashes))+'\n').encode()).hexdigest(),
        source=origin)
    selected.update(traces | input_hashes)
    selected.update(interfaces)
    row['lean_interface_inputs'] = dict(count=len(interfaces), missing=missing_file,
        source=origin, paths_sha256=hashlib.sha256(('\n'.join(sorted(interfaces))+'\n').encode()).hexdigest())
    pending = set(selected)
    assert len(bundles) >= len(checkpoint["batches"])
    path_digest = hashlib.sha256(("\n".join(report_files) + "\n").encode()).hexdigest()
    with subprocess.Popen(["zstd", "-q", "-d", "-c", packed], stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for entry in archive:
                if entry.name not in selected:
                    continue
                assert entry.name in pending and entry.isreg()
                pending.remove(entry.name)
                output = safe_output(entry.name)
                output.parent.mkdir(parents=True, exist_ok=True)
                with output.open("wb") as writer:
                    shutil.copyfileobj(archive.extractfile(entry), writer)
        while process.stdout.read(1024 * 1024):
            pass
        assert process.wait() == 0 and not pending
    assert safe_output('.lake/build/reg/lib/lean/Reg/D5/S3/Analytic/WalshVarianceTradeoff.trace').is_file()
    assert safe_output(missing_file).is_file()
    packed.unlink()
    row["report_triplets"] = dict(artifact=expected["artifact"], zip_sha256=expected["digest"],
                                   delta_sha256=checkpoint["sha256"], paths_sha256=path_digest,
                                   count=len(bundles), source=origin)
    print("Restored report ZIPs on macOS", len(bundles), flush=True)
    save()

expected_reports = {'identity': {'case': 'restored_scribe', 'revision': 'f4803bbe15da2fa1e368479cfc97a167500b5ccc', 'base': 'd22b9bf770a552f17f23a714c0ca3d79df71db6f', 'pin': {'version': 'v0.1.1-pr.164.359.g8be98d7c26f0', 'sha256': 'c329d93098e252c95cc2014c9c08b43ad32c74737283a3c8dbd84c01c08a4065', 'source_sha': '8be98d7c26f034d2b2fc3cf52b021f2b5e6c9d73', 'previous_pin': '542926765c75d71196d2041ca94f157a1a358863'}, 'plan': 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f', 'plan_artifact': 16358947852, 'run': '48456792095', 'attempt': '1', 'controller': '108c42f46e971d95cf2d0940966d23059c92f4f8', 'report_index': 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291', 'issuer': 'e7b5e7adfdf85a2d2261047f64a7db90a75a1dcb530fb002752968d51ba0f5b5', 'os': 'Linux', 'arch': 'aarch64'}, 'artifact': 16398281625, 'digest': 'sha256:beb126d758148e727fba81bb45d60ec9df62bf1244a8acc811cd7a4b410b956c', 'reports': ['c9422a8a8ed41b25fb0c91f8439423b2a662d6b4cdf0ae895ac8d44091d59074', 'cc719bd2f797dbfc43bd04908610af7f700f136c43f3c08c6d27e8836547dbf0', '0413d940dd1b9a26e114828a08c73e6980d3c7f8a21f440c63a825f2b0b0e5b8', 'dad392e1fc157669323a60540bdc974fa1dc2e8b43063a5ba5f58fc5b5f315c8', '67eb8b958a9c5bceddbb1abed5001c0af6e9ebf796e46dcdcf8d9e8d326e334a', 'bd11ecced9e04b5c2d3bbf62bc2d1e5ebaa78383231c48d414c64977b5c78f5e', 'd860cf8989483bfe0e93b2b3714bd4d27097813a605bb6318e08635ca782da2c', 'a0e03bc7826065c1b7e0feb1daaf9302c75035d8f76cae29728f23dc9c9108a5']}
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
    target = 'D5.S0.Conventions.TotalCode'
    assert target in plan['targets']
    environment = dict(os.environ, FULL_BUILD='0', LEAN_NUM_THREADS=str(min(4, os.cpu_count() or 1)))
    with (out/'prepare-native.log').open('w') as stream:
        subprocess.run(['make','lean-report-prepare','LEAN_TARGETS='+target],env=environment,stdout=stream,stderr=subprocess.STDOUT,check=True)
    workspace = Path('.lake/build/lean-inspector/producer/bin/reportWorkspace')
    description = subprocess.check_output(['file','-b',workspace],text=True).strip()
    assert workspace.is_file() and os.access(workspace,os.X_OK) and 'Mach-O' in description and 'arm64' in description
    row['native_report_workspace'] = dict(root=target,sha256=hashlib.sha256(workspace.read_bytes()).hexdigest(),file=description)
    save()
    config = Path('tools/lean-inspector-reg/.lake/config/1/lakefile.olean.trace')
    assert config.is_file() and not os.path.lexists('tools/.release-sha256')
    assert not os.path.lexists('Meta/tools-release.json')
    row['native_report_workspace']['config_sha256'] = hashlib.sha256(config.read_bytes()).hexdigest()
    save()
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
    assert 'HISTORY_PREPARE_PHASE' not in os.environ
    restore_report_triplets(out, row, tmp/'previous-preparation', expected_reports)
    prepare_omega_inputs(out,row)
    save()
    prepare_mathlib_archive(out,row)
    save()
    if 'HISTORY_NATIVE_BATCH' in os.environ:
        advance_fixed_native(row,plan,int(os.environ['HISTORY_NATIVE_BATCH']),[{'id': 16510971760, 'digest': 'sha256:bd726101b28520b6e26c622310fca7fb0aa3486a923e52d8c17140d33e4be5a6', 'size': 143857099, 'identity': {'source': 'f4803bbe15da2fa1e368479cfc97a167500b5ccc', 'case': 'restored_scribe', 'base': 'd22b9bf770a552f17f23a714c0ca3d79df71db6f', 'plan': 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f', 'head': 'b14be876c75be33457d8b04861716d569ec0381b', 'run': '48722608323', 'attempt': '1', 'system': 'Darwin', 'arch': 'arm64', 'batch': 2, 'count': 943, 'roots': 'fef3ad0843da6fb0005f6f00ab53bbffe0d5b0d53989ff55ebc9a2a72d730700'}, 'files': 1535, 'payload': '60236292109be9f92a11618902be13529e0992ef7c9ee70ae2f0b1fb991699fc'}, {'id': 16495963002, 'digest': 'sha256:3aa1c7a47b458edb590cf6603ee30c3375ade375f988c4c6be64f1dafc962e0b', 'size': 144926404, 'identity': {'source': 'f4803bbe15da2fa1e368479cfc97a167500b5ccc', 'case': 'restored_scribe', 'base': 'd22b9bf770a552f17f23a714c0ca3d79df71db6f', 'plan': 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f', 'head': 'b14be876c75be33457d8b04861716d569ec0381b', 'run': '48722608323', 'attempt': '1', 'system': 'Darwin', 'arch': 'arm64', 'batch': 3, 'count': 1051, 'roots': 'bbca700c495d020fb47781c97fb6ca03e10bd1a7f82f0598382c1e959783bd64'}, 'files': 1591, 'payload': 'd89af2a940805073b905689366fe36a9c9b72798ca9ebab501646af2823c0cad'}, {'id': 16524326538, 'digest': 'sha256:4ff609405f816bd1faf6aa8e817e87b6352d99badbdae684bc76fe036d52539b', 'size': 129108515, 'identity': {'source': 'f4803bbe15da2fa1e368479cfc97a167500b5ccc', 'case': 'restored_scribe', 'base': 'd22b9bf770a552f17f23a714c0ca3d79df71db6f', 'plan': 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f', 'head': 'b14be876c75be33457d8b04861716d569ec0381b', 'run': '48722608323', 'attempt': '1', 'system': 'Darwin', 'arch': 'arm64', 'batch': 5, 'count': 947, 'roots': 'c6d11a9c90f8f90668915ba2805be02234fe49d6c8cd1122b460be24fd80bdb3'}, 'files': 1015, 'payload': 'afcbf0356661765010529e04faa632a0c4846fd25d1e25d05005bdadcd2fb4ce'}, {'id': 16531825356, 'digest': 'sha256:7255971a20c1f7d7090e5b25afa890d02b24674c955f465f7b2438a172bdc4b7', 'size': 121257831, 'identity': {'source': 'f4803bbe15da2fa1e368479cfc97a167500b5ccc', 'case': 'restored_scribe', 'base': 'd22b9bf770a552f17f23a714c0ca3d79df71db6f', 'plan': 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f', 'head': 'b14be876c75be33457d8b04861716d569ec0381b', 'run': '48722608323', 'attempt': '1', 'system': 'Darwin', 'arch': 'arm64', 'batch': 6, 'count': 910, 'roots': 'e53b004efe56ba5eb25780ec28ad6a3cf830ce8015724c4365f9908e40503255'}, 'files': 943, 'payload': '4d5b0f3b7ef45ab9b4df691dbb59bd5160a174beca3aa702fdb057081b14ee0f'}, {'id': 16520224946, 'digest': 'sha256:07ca34cfa010b5c38492012cd0ad1c184af8c318ad54b3552462e85b24e6b342', 'size': 86343866, 'identity': {'source': 'f4803bbe15da2fa1e368479cfc97a167500b5ccc', 'case': 'restored_scribe', 'base': 'd22b9bf770a552f17f23a714c0ca3d79df71db6f', 'plan': 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f', 'head': 'b14be876c75be33457d8b04861716d569ec0381b', 'run': '48722608323', 'attempt': '1', 'system': 'Darwin', 'arch': 'arm64', 'batch': 7, 'count': 259, 'roots': 'cad33f5985ba0adbf163fa24e03a14d4cbd3eaa5b52769fa539dc236ad3eb4d8'}, 'files': 359, 'payload': '68d94f8a33f6c8df4507d04a730805f6c8a6632307ddb8da116caf4fcc98177c'}],{'id': 16580732473, 'digest': 'sha256:806992d4e872561af60986ee93ce11597c337bfe26c8b310b041cdc530dada64', 'size': 4116902, 'run': 48881876943, 'head': '6606a749defff6423e289849176a8bedd8bc56cf', 'payload': 'bdee3e1d4b78bcd518c45d00609e2df296a0046bf00557f242121e45ee1f93e8', 'log': '7c493c2f0e9ea57b44474ee00c9f606f6c8811e47544f8deebeeaa3bb9f055fe', 'files': 73, 'cursor': 601, 'first_half': 16542351757})
        raise SystemExit(0)
    install_fixed_native_parts(row,plan)
    save()
    produce_current_reports(out,row,plan,save)
    assert [b['sha256'] for b in row['direct_prewarm']] == expected_reports['reports']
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
        if value.startswith(('CI_','Build completed successfully','RESOURCE_OBSERVATION ','SCOPED_LEAN_REPORT ','COLD_BUILD_REFUSED','INFRASTRUCTURE_FAILURE','LEAN_CACHE ','make: ***','error:')):
            print(value[:1150],flush=True);save()
    row['exit']=child.wait();signal.alarm(0)
archive=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
row.update(seconds=round(time.monotonic()-started,2),after=sha(archive) if archive.is_file() else None,log_sha256=sha(out/'make.log'),tools=Path('tools').exists(),stamp=Path('tools/.release-sha256').read_text().strip() if Path('tools/.release-sha256').exists() else None)
save()
assert not row['timed_out'] and not git('diff','--name-only','HEAD')

assert row['exit']==0, row['exit']
