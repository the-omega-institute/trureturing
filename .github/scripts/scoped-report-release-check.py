"""对固定范围验证当前已发布的报告索引和生产自动并发。"""
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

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
    remote = Remote(bench.ROOT, kind='report')
    start = time.monotonic()
    index = remote.latest()
    assert index and index['kind'] == 'report'
    version = index['version']
    assert remote.published(version) == index
    assets = remote.catalog(version)[1]
    with tempfile.TemporaryDirectory(dir=area) as tmp:
        copy = Path(tmp) / 'index.json'
        remote.fetch(version, assets[INDEX], copy)
        assert bench.read(copy) == index
        assert 'sha256:' + bench.public.digest(copy) == assets[INDEX]['digest']
    discovery = time.monotonic() - start
    env = dict(os.environ, LEAN_CACHE_OBSERVE='1', STRATALINT_SCOPED_REPORT_DRIVER='direct',
               STRATALINT_NATIVE_REPORT_WORKERS='auto')
    command = [sys.executable, '-B', 'tools/scripts/worktree/lean_module_cache.py',
               '--repository', str(bench.ROOT), 'restore', '--kind', 'report', '--version', version,
               '--targets-file', str(area / 'targets')]
    start = time.monotonic()
    result = subprocess.run(command, env=env, text=True, capture_output=True)
    restore_seconds = time.monotonic() - start
    print(result.stdout, result.stderr, flush=True)
    stats = json.loads(result.stdout.strip().splitlines()[-1])
    assert stats['source'] == index['source'] and stats['reports_requested'] == scope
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
        assert outputs == ref['outputs']
        compiler = bench.compiled_files(bench.cache.checkout_targets(bench.ROOT, kind='report', requested=selected)[0],
                                        bench.read(output / 'logs/selected-modules.json'))
        assert compiler == bench.read(area / 'compiled.json')
    inventory = {name: {k: assets[name].get(k) for k in ('id','name','label','digest','size','state')}
                 for name in (INDEX, CANDIDATE, PROMOTED) if name in assets}
    bench.save(area / 'report-release.json', dict(scope=scope, candidate=os.environ['CANDIDATE_SHA'],
               controller=os.environ['GITHUB_SHA'], tools=bench.read(bench.ROOT/'Meta/tools-release.json'),
               run=os.environ['GITHUB_RUN_ID'], version=version, source=index['source'],
               compiler_version=index['compiler_version'], marker=remote.marker_source(), index_assets=inventory,
               reports_stats=stats, restore_exit_code=result.returncode, reasons=Counter(e['reason'] for e in events),
               discovery_seconds=discovery, restore_seconds=restore_seconds, report_seconds=report_seconds,
               consumer_seconds=consumer_seconds, transfers=transfers, fetched=sorted(fetched),
               exact=sorted(exact), staged=sorted(staged), conflicts=sorted(conflicts), reused=sorted(reused), work=work, consumers=codes,
               verdicts=verdicts, outputs=outputs, scope_hash=bench.names_hash(sorted(selected)),
               compiler_sha256=bench.public.digest(area/'compiled.json'),
               source_inputs_sha256=ref['source_inputs_sha256'],semantic_origins_sha256=ref['semantic_origins_sha256']))


if __name__ == '__main__':
    main()
