"""对固定范围验证当前已发布的报告索引和生产自动并发。"""
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile

sys.path.insert(0, str(Path.cwd() / 'tools/benchmarks'))
import scoped_report as bench
from lean_module_remote import Remote, INDEX, PROMOTED, CANDIDATE


def main():
    area = Path(os.environ['RUNNER_TEMP']) / 'bench'
    scope = int(os.environ['SCOPE'])
    bench.pinned(scope)
    ref = bench.read(area / 'reference.json')
    selected = set(ref['names'])
    bench.clear_report_state()
    env = dict(os.environ, LEAN_CACHE_OBSERVE='1', STRATALINT_SCOPED_REPORT_DRIVER='direct',
               STRATALINT_NATIVE_REPORT_WORKERS='auto')
    initial_live = [n for n in selected if any((bench.BUILD / f).exists() for f in bench.report_paths(n))]
    assert not initial_live and not (bench.STATE/'report-candidates').exists()
    command = [sys.executable, '-B', 'tools/scripts/worktree/lean_module_cache.py',
               '--repository', str(bench.ROOT), 'restore', '--kind', 'report',
               '--targets-file', str(area / 'targets')]
    start = time.monotonic()
    result = subprocess.run(command, env=env, text=True, capture_output=True)
    restore_seconds = time.monotonic() - start
    print(result.stdout, result.stderr, flush=True)
    stats = json.loads(result.stdout.strip().splitlines()[-1])
    assert stats['source'] and stats['reports_requested'] == scope
    assert result.returncode == int(stats['reports_restored'] != scope)
    events = [json.loads(line.split(' ', 1)[1]) for line in result.stderr.splitlines()
              if line.startswith('LEAN_CACHE_OBSERVATION ')]
    events = [e for e in events if e['kind'] == 'report']
    transfers = [json.loads(line.split(' ', 1)[1]) for line in result.stderr.splitlines()
                 if line.startswith('LEAN_CACHE_TRANSFER ')]
    assert transfers and all(t['kind'] == 'report' and t['status'] == 'completed' and t['archive_bytes'] > 0
                             for t in transfers), transfers
    fetched = {e['module'] for e in events if e['reason'] == 'fetched'}
    exact = {e['module'] for e in events if e['reason'] == 'installed'}
    staged = {e['module'] for e in events if e['reason'] == 'candidate-staged'}
    conflicts = {e['module'] for e in events if e['reason'] == 'conflict'}
    assert fetched and fetched == exact | staged | conflicts and not exact & staged
    assert len(exact) == stats['reports_restored'] and fetched <= selected
    restored_origin = {}
    for name in sorted(exact | staged):
        part = bench.report_paths(name)[0]
        bundle = bench.BUILD / part if name in exact else bench.STATE / 'report-candidates' / part.name
        with zipfile.ZipFile(bundle) as archive:
            restored_origin[name] = json.loads(archive.read(bench.public.RAW + '.provenance.json'))
    with tempfile.TemporaryDirectory(dir=area) as tmp:
        output = Path(tmp)
        with bench.guard_lake(area, env, True) as guarded:
            start = time.monotonic()
            bench.produce(area, output, guarded)
            report_seconds = time.monotonic() - start
        report = output / bench.FILENAME
        codes, verdicts = bench.consumers(area, report)
        consumer_seconds = time.monotonic() - start - report_seconds
        work = bench.read(output / 'logs/work.json')
        computed = set(work['extracted_module_names'])
        reused = set(work['staged_report_hits']) | set(work['live_report_hits'])
        assert selected == computed | reused and not computed & reused and reused <= fetched
        expected_workers = min(2, (len(computed) + 99) // 100)
        assert not work['compiled_modules'] and work['extraction_workers'] == expected_workers
        outputs = bench.report_hashes(report)
        expected_outputs = ref['outputs']
        actual_origins = bench.read(bench.public.member(report, '.provenance.json'))
        reference_origins = bench.read(bench.public.member(area / 'reference' / bench.FILENAME, '.provenance.json'))
        differences = [suffix for suffix in expected_outputs if outputs[suffix] != expected_outputs[suffix]]
        keys = set(ref['production_origin'])
        assert keys == {'producer_sources_sha256', 'inspector_executable_sha256'}
        print('实测各输出摘要', outputs, '原始 Lake', expected_outputs, flush=True)
        assert all(suffix == '.provenance.json' for suffix in differences)
        assert {k:v for k,v in actual_origins.items() if k != 'module_origins'} == {
            k:v for k,v in reference_origins.items() if k != 'module_origins'}
        changed = {}
        validated = []
        for name in sorted(selected):
            observed = actual_origins['module_origins'][name]
            fresh = reference_origins['module_origins'][name]
            assert set(observed) == set(fresh)
            diff = sorted(k for k in fresh if observed[k] != fresh[k])
            assert set(diff) <= keys and (not diff or name in reused), (name,diff)
            if diff:
                changed[name] = diff
            if name in reused:
                module_zip = bench.BUILD / bench.report_paths(name)[0]
                with zipfile.ZipFile(module_zip) as archive:
                    member = bench.public.RAW + '.provenance.json'
                    assert observed == json.loads(archive.read(member)) == restored_origin[name], name
                validated.append(name)
        provenance_evidence = dict(different_output_suffixes=differences, different_origin_fields=changed,
                                   release_reuse_origin_crosschecked=validated,
                                   source_digest_counts=Counter(o['producer_sources_sha256'] for o in actual_origins['module_origins'].values()),
                                   executable_digest_counts=Counter(o['inspector_executable_sha256'] for o in actual_origins['module_origins'].values()))
        compiler = bench.compiled_files(bench.cache.checkout_targets(bench.ROOT, kind='report', requested=selected)[0],
                                        bench.read(output / 'logs/selected-modules.json'))
        assert compiler == bench.read(area / 'compiled.json')
    frozen = area / 'frozen-module-packages'
    frozen.mkdir()
    for dirname in ('modules', 'judge-inputs', 'report-candidates'):
        source = bench.STATE / dirname
        if source.is_dir():
            shutil.copytree(source, frozen / dirname)
    fingerprints = {n: {p.name:bench.public.digest(frozen / 'modules' / p.name) for p in bench.report_paths(n)}
                    for n in sorted(selected)}
    paired = {}
    for driver in ('lake','direct'):
        bench.clear_report_state()
        for dirname in ('modules','judge-inputs','report-candidates'):
            if (frozen / dirname).is_dir():
                shutil.copytree(frozen / dirname, bench.STATE / dirname)
        with tempfile.TemporaryDirectory(dir=area) as temp:
            output = Path(temp)
            environment = dict(env, STRATALINT_SCOPED_REPORT_DRIVER=driver)
            with bench.guard_lake(area, environment, driver == 'direct') as guarded:
                bench.produce(area, output, guarded)
            rep = output / bench.FILENAME
            paired[driver] = dict(outputs=bench.report_hashes(rep),
                                  consumers=bench.consumers(area,rep),
                                  work=bench.read(output/'logs/work.json'))
        for name in sorted(selected):
            for part in bench.report_paths(name):
                assert bench.public.digest(bench.BUILD/part) == fingerprints[name][part.name], (driver,name,part)
        assert not paired[driver]['work']['compiled_modules'] and not paired[driver]['work']['extracted_modules']
        assert paired[driver]['outputs'] == outputs and paired[driver]['consumers'] == (codes,verdicts), driver
    print('同一组发行与补齐模块包的 Lake 和 direct 五份完全一致',flush=True)
    remote = Remote(bench.ROOT, kind='report')
    start = time.monotonic()
    version = remote.version(stats['source'])
    index = remote.published(version)
    assert index and index['kind'] == 'report'
    assert version == index['version']
    assets = remote.catalog(version)[1]
    with tempfile.TemporaryDirectory(dir=area) as tmp:
        copy = Path(tmp) / 'index.json'
        remote.fetch(version, assets[INDEX], copy)
        assert bench.read(copy) == index
        assert 'sha256:' + bench.public.digest(copy) == assets[INDEX]['digest']
    audit_seconds = time.monotonic() - start
    assert stats['source'] == index['source']
    inventory = {name: {k: assets[name].get(k) for k in ('id','name','label','digest','size','state')}
                 for name in (INDEX, CANDIDATE, PROMOTED) if name in assets}
    bench.save(area / 'report-release.json', dict(scope=scope, candidate=os.environ['CANDIDATE_SHA'],
               controller=os.environ['GITHUB_SHA'], tools=bench.read(bench.ROOT/'Meta/tools-release.json'),
               run=os.environ['GITHUB_RUN_ID'], version=version, source=index['source'],
               compiler_version=index['compiler_version'], marker=remote.marker_source(), index_assets=inventory,
               reports_stats=stats, restore_exit_code=result.returncode, restore_command=command[2:],
               initial_live_modules=initial_live, initial_staged_modules=0, reasons=Counter(e['reason'] for e in events),
               audit_seconds=audit_seconds, restore_seconds=restore_seconds, report_seconds=report_seconds,
               restore_and_report_seconds=restore_seconds+report_seconds,
               restore_through_consumers_seconds=restore_seconds+report_seconds+consumer_seconds,
               consumer_seconds=consumer_seconds, transfers=transfers, fetched=sorted(fetched),
               exact=sorted(exact), staged=sorted(staged), conflicts=sorted(conflicts), reused=sorted(reused), work=work, consumers=codes,
               verdicts=verdicts, outputs=outputs, reference_outputs=expected_outputs, provenance=provenance_evidence, frozen_members=bench.semantic_digest(fingerprints),
               frozen_pair=paired, scope_hash=bench.names_hash(sorted(selected)),
               compiler_sha256=bench.public.digest(area/'compiled.json'),
               source_inputs_sha256=ref['source_inputs_sha256'],semantic_origins_sha256=ref['semantic_origins_sha256']))


if __name__ == '__main__':
    main()
