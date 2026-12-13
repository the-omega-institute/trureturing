def prepare_native_portion(out, row, plan):
    from time import monotonic
    tmp = Path(os.environ['RUNNER_TEMP'])
    source = tmp/'native-input'
    expected = {'identity': {'case': 'candidate', 'revision': '734d5b9ea78d7490833dbd1e4c0dcb83f463c415', 'base': '2f945e7926e9d7c2263f3690c56fe4a70d03b8a2', 'pin': {'version': 'v0.1.1-pr.164.391.g96d80f5096c1', 'sha256': 'c11368ef8ac46a73a0f98a72e84e35a8f3561ae8451c3841fe86dfddc13d9191', 'source_sha': '96d80f5096c1b6a360b6e944fea832152b8a0a3f', 'previous_pin': '6a2b7fff58335302f52c53b37d8e9e8e523a782b'}, 'plan': '1af753b289f040bb45d3ed37478c67eaee186af371ea87603bd8fcec97008c77', 'plan_artifact': 16448425872, 'run': '48630913602', 'attempt': '1', 'controller': 'ca6f2d89d5ecc73faefd6784ad4d1fe3dd956d66', 'report_index': 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291', 'issuer': 'f85ffdbf28c0249d6c124b841e3974236971fc9e98f3a69daab354cbdac89637', 'os': 'Darwin', 'arch': 'arm64'}, 'sha256': '8cf9d03a302675eaa7f7daf79506ed876cedfc2645f586a272380944cdc232b7', 'cursor': 949, 'source': 16478818926}
    old = json.loads((source/'checkpoint.json').read_bytes())
    assert row['platform']=='Darwin' and row['arch']=='arm64' and row['case']=='candidate'
    assert row['revision']=='c9b7ec3c10f66650bf37bde32a5d79c96a0a7b50' and git('rev-parse','HEAD')=='c9b7ec3c10f66650bf37bde32a5d79c96a0a7b50'
    assert old['identity']==expected['identity'] and old['sha256']==expected['sha256']
    identity=old['identity']
    assert (identity['os'],identity['arch'])==('Darwin','arm64')
    assert identity['plan']==row['project_cache']['plan_sha256'] and identity['report_index']==row['project_cache']['report_candidates']['index']
    assert identity['issuer']==row['project_cache']['component_sha256'] and identity['pin']==row['pin'] and identity['base']==row['base']
    assert disk_digest(source/'delta.tar.zst')==old['sha256']
    before=inventory()
    for name in old['removed']:
        safe_output(name).unlink(missing_ok=True)
    apply_delta(source/'delta.tar.zst',old['files'])
    targets=plan['targets']
    assert len(targets)==7301 and len(set(targets))==len(targets) and len(plan['programs'])==142
    dest=tmp/'native-progress'
    dest.mkdir()
    state=expected['cursor']
    if 'cursor' in old:
        assert state==old['cursor'] and old['target']==row['revision']
    else:
        assert old['stage']==3 and old['prepare_portions']==expected['portions'] and state==768
        for group in old['prepare_portions']:
            part,=group
            sequence=targets[part['start']:part['end']]
            assert part['roots']==hashlib.sha256(('\n'.join(sequence)+'\n').encode()).hexdigest()

    inherited=set(old['files'])
    original_removed=set(old['removed'])
    # The accepted previous checkpoint remains intact if the runner stops during the next native build.
    packed=dest/'delta.tar.zst'
    shutil.copyfile(source/'delta.tar.zst',packed)
    (dest/'checkpoint.json').write_text(json.dumps(old))
    start=monotonic()
    imports=['D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateLow', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateMiddle', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateWide', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedRatio', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingLowGapComparison', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapDerivative']
    assert targets[949]=='Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature'
    def local_imports(module):
        from pathlib import Path
        text=Path(module.replace('.','/')+'.lean').read_text()
        return [l.split()[1] for l in text.splitlines() if l.startswith('import D5.')]
    assert local_imports(targets[949])==[targets[949][4:]]
    assert local_imports(targets[949][4:])==imports[4:]
    assert local_imports(imports[4])==imports[1:4]
    assert local_imports(imports[1])==[imports[0]]
    offset=0
    assert old.get('completed_imports',[])==imports[:offset]
    completed=imports[:offset]
    steps=[]
    size=1
    while state<len(targets) and monotonic()-start<3*3600:
        stop=min(len(targets),state+size)
        dependency=state==949 and len(completed)<len(imports)
        if dependency:
            stop=state
            selected=[imports[len(completed)]]
        else:
            selected=targets[state:stop]
        name='LEAN_TARGETS='+' '.join(sorted(selected))
        env=os.environ|dict(FULL_BUILD='0',LEAN_NUM_THREADS=str(min(4,os.cpu_count() or 1)))
        start_step = monotonic()
        def record_timing(phase, **extra):
            record = dict(phase=phase, start=state, end=stop, roots=selected,
                          elapsed_seconds=round(monotonic()-start_step, 2), **extra)
            with (out/'native-root-timing.jsonl').open('a') as log:
                print(json.dumps(record), file=log)
            print('NATIVE_ROOT_TIMING', json.dumps(record), flush=True)
        record_timing('start',dependency=dependency)
        import signal
        with (out/'darwin-native-prepare.log').open('ab') as stream:
            command = ['make','lean-report-prepare',name]
            if dependency:
                command=['lake','build','+'+selected[0]+':olean']
                env['LEAN_NUM_THREADS']='2'
            child = subprocess.Popen(command, env=env,
                                     start_new_session=True, stdout=stream, stderr=subprocess.STDOUT)
            try:
                status = child.wait(timeout=min(220*60,max(60,245*60-(monotonic()-start))))
            except subprocess.TimeoutExpired:
                # Capture only the executable names and CPU time of this Make invocation.
                table = subprocess.check_output(['ps', '-axo', 'pid=,ppid=,time=,comm='], text=True)
                procs = [line.strip().split(None, 3) for line in table.splitlines()]
                children = {str(child.pid)}
                for _ in range(len(procs)):
                    found = {p[0] for p in procs if len(p)==4 and p[1] in children} - children
                    if not found: break
                    children.update(found)
                import re
                names=[]
                for entry in procs:
                    if entry and entry[0] in children and entry[-1].endswith('/lean'):
                        argv=subprocess.run(['ps','-p',entry[0],'-o','args='],capture_output=True,text=True)
                        names.extend(re.findall(r'(?:D5|Reg|Mathlib)/[A-Za-z0-9_/]+[.]lean',argv.stdout))
                record_timing('timeout', processes=[p for p in procs if p and p[0] in children],lean_files=names)
                try:
                    os.killpg(child.pid, signal.SIGTERM)
                    child.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    os.killpg(child.pid, signal.SIGKILL)
                    child.wait()
                except ProcessLookupError:
                    child.wait()
                status = 124
        elapsed = monotonic()-start_step
        if status==0 and dependency:
            with (out/'darwin-native-prepare.log').open('ab') as check:
                subprocess.run(['lake','--no-build',*command[1:]],env=env,check=True,stdout=check,stderr=subprocess.STDOUT)
            assert (Path('.lake/build/lib/lean')/(selected[0].replace('.','/')+'.olean')).is_file()
        record_timing('exit', status=status)
        if status:
            break
        # Aim for a ten-minute batch and grow by at most a factor of two.
        size = max(1, min(32, size*2, int(len(selected)*600/max(1,elapsed))))
        if dependency:
            completed.append(selected[0])
            size=1
        after=inventory()
        paths=(inherited & after.keys())|{n for n,value in after.items() if value!=before.get(n)}
        removed=(original_removed | (before.keys()-after.keys()))-after.keys()
        next_archive=tmp/'native-next.tar.zst'
        write_delta(next_archive,paths)
        digest=disk_digest(next_archive)
        steps.append(dict(start=state,end=stop,dependency=dependency,roots=hashlib.sha256(json.dumps(selected,separators=(',',':')).encode()).hexdigest()))
        record=dict(identity=identity,completed_imports=completed,target=row['revision'],source=expected['source'],cursor=stop,prior_cursor=expected['cursor'],
                    steps=steps,files=sorted(paths),removed=sorted(removed),sha256=digest,
                    controller=os.environ['GITHUB_SHA'],run=os.environ['GITHUB_RUN_ID'],attempt=os.environ['GITHUB_RUN_ATTEMPT'])
        next_record=tmp/'native-next.json'
        next_record.write_text(json.dumps(record,separators=(',',':')))
        # The upload step runs only after this program exits.
        next_archive.replace(packed)
        next_record.replace(dest/'checkpoint.json')
        state=stop
        (out/'native-status.json').write_text(json.dumps({k:record[k] for k in ('cursor','run','controller','steps','sha256','completed_imports')}))
        print('Darwin native preparation finished',state,'of',len(targets),'roots;',len(paths),'members',flush=True)
    assert steps, 'no additional native roots finished'
    raise SystemExit(0)

"""Import the portable Lean results associated with the same ordinary business sources."""

def portable_outputs(checkpoint):
    available = set(checkpoint['files'])
    report = re.compile(r'(?:Reg/)?\.lake/build/lean-inspector/modules/[A-Za-z0-9_.]+\.zip')
    bundles = {name for name in available if report.fullmatch(name)
               and name + '.hash' in available and name + '.trace' in available}
    triplets = {name + ext for name in bundles for ext in ('', '.hash', '.trace')}
    assert bundles and triplets <= available
    roots = ('.lake/build/lib/lean/D5/', '.lake/build/reg/lib/lean/Reg/')
    facets = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
    interfaces = {p for p in available if p.startswith(roots) and p.endswith(facets)}
    traces = {p[:-6] + '.trace' for p in interfaces if p.endswith('.olean')}
    companions = {p + '.hash' for p in interfaces}
    assert interfaces
    return triplets | interfaces | ((traces | companions) & available), len(bundles), len(interfaces)


def stage_portable_scribe(tmp, row, native_paths, settings):
    folder = tmp / 'portable-scribe'
    source = json.loads((folder/'checkpoint.json').read_bytes())
    assert source['stage'] == 7 and source['identity'] == settings['identity']
    assert source['sha256'] == settings['payload'] and not source['removed']
    assert [b['sha256'] for b in source['batches']] == settings['reports']
    assert all(b['driver']=='direct' and b['exit']==0 for b in source['batches'])
    assert row['revision'] == settings['checkout'] and row['case'] in ('candidate', 'scribe', 'admission', 'restored_scribe', 'restored_admission')
    assert row['platform'] == 'Darwin' and row['arch'] == 'arm64'
    identity = source['identity']
    assert identity['plan'] == row['project_cache']['plan_sha256']
    assert identity['report_index'] == row['project_cache']['report_candidates']['index']
    assert identity['base'] == row['base'] and identity['pin'] == row['pin']
    payload = folder/'delta.tar.zst'
    trimmed=json.loads((folder/'portable.json').read_bytes())
    assert trimmed == {'identity': {'head': '7c0c68dd30445fb39b9d6c9651741acc73f9ed8c', 'run': '48747171474', 'attempt': '1'}, 'source': 'a206fe29a45af3dcbd26284465d951a1eb039bcc898e5232130531949fcf85d1', 'asset': 16488723302, 'filtered': '3bcace725f4eecb836752a7d091b06f7edb5f2d00d45180b92a4912d32ae5ba9', 'paths': '5d2a909cd422bbb0ede8dc54319ab3f8cf84d13098aabd1346dcacbb35bd934b', 'reports': 20901, 'interfaces': 4882, 'files': 74608, 'bytes': 5075357269} and trimmed['source']==source['sha256']
    assert disk_digest(payload)==trimmed['filtered']
    assert payload.stat().st_size==trimmed['bytes']

    members, bundles, interfaces = portable_outputs(source)
    saved = members & native_paths
    needed = members - saved
    pending = set(needed)
    with subprocess.Popen(['zstd','-q','-d','-c',payload], stdout=subprocess.PIPE) as child:
        with tarfile.open(fileobj=child.stdout,mode='r|') as archive:
            for member in archive:
                if member.name not in needed:
                    continue
                assert member.isreg() and member.name in pending
                pending.remove(member.name)
                target = safe_output(member.name)
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open('wb') as sink:
                    shutil.copyfileobj(archive.extractfile(member), sink)
                os.utime(target,(member.mtime,member.mtime))
        while child.stdout.read(1024*1024):
            pass
        assert child.wait() == 0 and not pending
    payload.unlink()
    receipt = dict(asset=settings['asset'], payload=settings['payload'], source=identity['revision'],
                   checkout=row['revision'], bundles=bundles, interfaces=interfaces, imported=len(needed),
                   native_kept=len(saved), paths=hashlib.sha256(('\n'.join(sorted(needed))+'\n').encode()).hexdigest())
    print('DARWIN_PORTABLE_SCRIBE',json.dumps(receipt),flush=True)
    return receipt


def stage_darwin_inputs(out, row, plan):
    reference = {'identity': {'case': 'restored_scribe', 'revision': '746629bfd2222e7ce11e7a6e8a1cb0816b352354', 'base': '2f945e7926e9d7c2263f3690c56fe4a70d03b8a2', 'pin': {'version': 'v0.1.1-pr.164.391.g96d80f5096c1', 'sha256': 'c11368ef8ac46a73a0f98a72e84e35a8f3561ae8451c3841fe86dfddc13d9191', 'source_sha': '96d80f5096c1b6a360b6e944fea832152b8a0a3f', 'previous_pin': '6a2b7fff58335302f52c53b37d8e9e8e523a782b'}, 'plan': '1af753b289f040bb45d3ed37478c67eaee186af371ea87603bd8fcec97008c77', 'plan_artifact': 16448425872, 'run': '48630913602', 'attempt': '1', 'controller': 'ca6f2d89d5ecc73faefd6784ad4d1fe3dd956d66', 'report_index': 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291', 'issuer': 'e7b5e7adfdf85a2d2261047f64a7db90a75a1dcb530fb002752968d51ba0f5b5', 'os': 'Linux', 'arch': 'aarch64'}, 'checkout': '7a59ffa16d802c235e7ed058693cfe1705261518', 'asset': 16488723302, 'digest': 'sha256:987ebc3423013b29f3aac743f702f2bce03203fc6dbd66f8f47f7027b356b43e', 'payload': 'a206fe29a45af3dcbd26284465d951a1eb039bcc898e5232130531949fcf85d1', 'reports': ['319c4c6b1d3f54e221c4a9ce53f2ce71171d3f70c56e09e9c8f333e46495b003', '002fafea09bc8f71477dc7822097c6aed1f596a0c1af06bdc7953d7c7e046671', '4e2a6829f00c508a95784e7dd05b631feea702eeb8e19e1a8fd26b03d0f6562e', 'c384f9ff39326fd7cd66e72f4a0a263d5ade4873e8c5fb7e983e87a31101ec64', 'd9876d90128fb3fcf31fb3fdd1795409a31127d93270745917c936dcfb5a2497', '22afe116f420ddac421d0e6dfbf47cf870b93bbc09ea6d94373e2a4ebdd1debb', 'caf2f7988e5a61164cd68fef9a5ccadb392a6f6b007fe7888defac1d13a44a08', '303387c518f3c9bf93655c5998abfd9637657f85f4fb312274d37d6bdfa056bf']}
    reference['checkout'] = row['revision']
    tmp = Path(os.environ['RUNNER_TEMP'])
    row['portable_checkpoint'] = stage_portable_scribe(tmp, row, set(), reference)
    source = tmp/'portable-scribe'
    checkpoint = json.loads((source/'checkpoint.json').read_bytes())
    reference_rows = checkpoint['batches']
    assert len(reference_rows) == 8 and sum(x['roots'] for x in reference_rows) == len(plan['targets']) == 7301
    assert len(plan['programs']) == 142
    for i, batch in enumerate(reference_rows):
        assert batch['index'] == i
        logname = f'prewarm-{i}-direct.log'
        assert disk_digest((tmp/'portable-logs')/logname) == batch['log_sha256']
        shutil.copyfile((tmp/'portable-logs')/logname, out/logname)
    listing = 'generated-report-tools-after-prewarm.json'
    parked, = checkpoint['parked']
    assert disk_digest((tmp/'portable-logs')/listing) == parked['sha256']
    shutil.copyfile((tmp/'portable-logs')/listing, out/listing)
    row['direct_prewarm'] = reference_rows
    row['parked_report_workspaces'] = [parked]
    row['portable_projection'] = {'id': 16500664843, 'digest': 'sha256:89457b2d27eb999fcf6e97de064c3d8a49e07bbbe6323139cfae4e79fd796893', 'source': 16488723302}
    row['reference_platform'] = checkpoint['identity']['os']
    row['reference_artifact'] = reference['asset']
    assert row['reference_platform'] == 'Linux'
    save()

def retain_emitted_bundle(value,row):
    import re
    matched=re.fullmatch(r'SCOPED_LEAN_REPORT path=(\S+) sha256=([a-f0-9]{64})',value)
    if not matched:return
    entries=row.setdefault('real_default_bundles',[])
    n=len(entries); report=Path(matched[1])
    assert report.parent.name==str(n) and matched[2]==row['direct_prewarm'][n]['sha256']==disk_digest(report)
    dest=Path(os.environ['RUNNER_TEMP'])/'native-default-bundles'/str(n)
    dest.mkdir(parents=True)
    for suffix in ('','.sha256','.input.attestation','.provenance.json','.materials.zip'):
        member=Path(str(report)+suffix)
        assert member.is_file() and not member.is_symlink()
        save_as=dest/('scoped-lean-report.json'+suffix)
        try: os.link(member,save_as)
        except OSError as exc:
            import errno
            if exc.errno!=errno.EXDEV:raise
            shutil.copyfile(member,save_as)
    entries.append(dict(batch=n,sha256=matched[2],bytes=report.stat().st_size))
    print('NATIVE_DEFAULT_BUNDLE',n,matched[2],flush=True)
    save()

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
        assert phase==8 and identity['run']==os.environ['GITHUB_RUN_ID']
        previous=dict(identity,run='48630913602',controller='ca6f2d89d5ecc73faefd6784ad4d1fe3dd956d66',plan_artifact=16448425872)
        assert identity['case']=='fixed_admission' and identity['revision']=='c9b7ec3c10f66650bf37bde32a5d79c96a0a7b50'
        previous.update(case='restored_scribe',revision='746629bfd2222e7ce11e7a6e8a1cb0816b352354')
        inherited,removed = restore_checkpoint(tmp/'previous-preparation',previous,7,out,row)
        assert not (tmp/'previous-preparation/delta.tar.zst').exists()
        assert [b['sha256'] for b in row['direct_prewarm']]==['319c4c6b1d3f54e221c4a9ce53f2ce71171d3f70c56e09e9c8f333e46495b003', '002fafea09bc8f71477dc7822097c6aed1f596a0c1af06bdc7953d7c7e046671', '4e2a6829f00c508a95784e7dd05b631feea702eeb8e19e1a8fd26b03d0f6562e', 'c384f9ff39326fd7cd66e72f4a0a263d5ade4873e8c5fb7e983e87a31101ec64', 'd9876d90128fb3fcf31fb3fdd1795409a31127d93270745917c936dcfb5a2497', '22afe116f420ddac421d0e6dfbf47cf870b93bbc09ea6d94373e2a4ebdd1debb', 'caf2f7988e5a61164cd68fef9a5ccadb392a6f6b007fe7888defac1d13a44a08', '303387c518f3c9bf93655c5998abfd9637657f85f4fb312274d37d6bdfa056bf']
        row['source_eight_reports']=16488723302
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
    assert selection['candidate'] == '734d5b9ea78d7490833dbd1e4c0dcb83f463c415' and selection['origin'] == row['base']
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
        stage_darwin_inputs(out,row,plan)
        prepare_native_portion(out,row,plan)
    else:
        produce_current_reports(out,row,plan,save)
    assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
    assert not subprocess.check_output(['git','diff','--name-only','HEAD'])

prepare(out,row,save)
subprocess.run(['mise','-C','Meta/current-admission','install','http:trureturing-admission'],check=True)
installed = subprocess.check_output(['mise','-C','Meta/current-admission','which','trureturing-admission','--tool','http:trureturing-admission'],text=True).strip()
version = '0.1.0-alpha.34.pr.392' if case == 'admission' else '0.1.0-alpha.37.pr.381'
assert '/'+version+'/' in installed and os.access(installed,os.X_OK)
row['selected_admission'] = dict(path=installed,native=disk_digest(Path(installed)),managed=disk_digest(Path(installed).parent/'managed/StrataLint.dll'))
save()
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
        retain_emitted_bundle(value,row)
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
