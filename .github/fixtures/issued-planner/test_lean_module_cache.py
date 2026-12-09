"""End-to-end compiler shard selection, incremental publication and restart with real Lake artifacts."""

from dataclasses import replace
import hashlib
import io
import os
from pathlib import Path
from types import SimpleNamespace
import json
import shutil
import subprocess
import tarfile
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

sys.path.append(str(Path("tools/scripts/worktree").resolve()))

import lean_module_cache as cache
from lean_module_dag import SeedShardArchives, assigned_units, group_units, worker_modules
from lean_artifact_inventory import Module, PROJECT_BUILD
from lean_module_shards import pack_shard, restore_shard


class MemoryRemote:
    from lean_module_remote import Remote
    compiler_evidence = Remote.compiler_evidence
    compiler_receipts = Remote.compiler_receipts

    def physical_checkpoints(self, plan):
        return []  # Tests model the authenticated release inventory when exercising physical recovery.

    def cache_entries(self, kind):
        if kind == 'unit':
            return {cache_id: dict(version='actions-cache', bytes=len(data), sha256=sha)
                    for (cache_id, sha), data in self.unit_artifacts.items()}
        return {}

    def __init__(self):
        self.indexes = {}
        self.rows = {}
        self.assets = {}
        self.deadline = None
        self.layouts = {}
        self.publications = {}
        self.saves = []
        self.fail = None
        self.catalogs = []
        self.unit_artifacts = {}

    def confirmed(self, rows):
        return rows

    def latest(self, version=None):
        return self.indexes.get(version)

    def partials(self, plan):
        return {n: self.rows[r['fingerprint']] for n, r in plan['shards'].items() if r['fingerprint'] in self.rows}

    def save_compiler_catalog(self, version, catalog):
        self.catalogs.append(catalog)

    def compiler_seeds(self, plan):
        from lean_module_dag import recovery_index
        assets = {name: (tag, dict(digest='sha256:' + hashlib.sha256(data).hexdigest(),
                                  state='uploaded', size=len(data)))
                  for (tag, name), data in self.assets.items()}
        for key, row in self.cache_entries('unit').items():
            assets['compiler-unit-' + key + '.tar.gz'] = (
                row['version'], dict(digest='sha256:' + row['sha256'], state='uploaded', size=row['bytes']))
        return recovery_index(plan, reversed(self.catalogs), assets)

    def save(self, plan, name, path, row):
        if self.fail == name:
            raise InterruptedError(name)
        if row['asset'].startswith('compiler-unit-'):
            row = dict(row, version='actions-cache')
            key = row.get('cache_id', row['fingerprint']), row['sha256']
            data = path.read_bytes()
            assert self.unit_artifacts.setdefault(key, data) == data
        else:
            key = row['version'], row['asset']
            assert key not in self.assets
            self.assets[key] = path.read_bytes()
        self.rows[row['fingerprint']] = row
        self.saves.append(name)
        return row

    def staged_index(self, version):
        return self.latest(version)

    def publication_layout(self, version, name=None):
        return self.publications.get((version, name) if name else version)

    def save_publication_layout(self, version, layout):
        assert self.publications.setdefault(version, layout) == layout

    def splits(self, plan):
        return {n: self.layouts[n, r['fingerprint']] for n, r in plan['shards'].items() if (n, r['fingerprint']) in self.layouts}

    def save_split(self, plan, name, layout):
        fingerprint = plan['shards'][name]['fingerprint']
        assert self.layouts.setdefault((name, fingerprint), layout) == layout

    def download(self, row, output):
        from lean_module_remote import ACTIONS_CACHE, CompilerCacheMiss
        if row['version'] == ACTIONS_CACHE:
            key = row.get('cache_id', row['fingerprint']), row['sha256']
            if key not in self.unit_artifacts:
                raise CompilerCacheMiss(row['asset'])
            output.write_bytes(self.unit_artifacts[key])
        else:
            output.write_bytes(self.assets[row['version'], row['asset']])

    def publish(self, index):
        assert self.indexes.setdefault(index['version'], index) == index


class LakeSeedRestore(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source, self.mathlib = 'a' * 40, 'b' * 40
        self.module = Module('trureturing', Path('D5/A.lean'), Path('.'))
        self.name = 'D5.A'
        self.modules = {self.name: self.module}
        (self.root / self.module.source).parent.mkdir()
        (self.root / self.module.source).write_text('def a := 1\n')
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')
        self.enterContext(patch.object(cache.inventory, 'workspace_modules', return_value=self.modules))
        self.enterContext(patch('lean_cache.binary_platform', return_value=('linux', 'arm64')))
        self.enterContext(patch.dict(cache.os.environ, {name: '' for name in
                                                        ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT',
                                                         'LEAN_OPTS', 'ELAN_TOOLCHAIN')}))
        self.remote = Mock(spec=['download', 'publication_layout', 'published', 'latest', 'staged_index'])

    def write_dependency_pin(self, revision):
        (self.root / 'lakefile.toml').write_text(
            f'name = "trureturing"\n[[lean_lib]]\nname = "D5"\n'
            f'[[require]]\nname = "fixture"\ngit = "https://example.com/fixture"\nrev = "{revision}"\n')
        (self.root / 'lake-manifest.json').write_text(json.dumps({'packages': [
            {'type': 'git', 'name': 'mathlib', 'rev': self.mathlib},
            {'type': 'git', 'name': 'fixture', 'rev': revision}]}))

    def release_before_pin_update(self):
        self.write_dependency_pin('c' * 40)
        _, old = cache.checkout_targets(self.root)
        version = cache.VERSION_PREFIX + self.source
        row = {'artifact_kind': 'compiler', 'members': [self.name]}
        index = dict(schema=cache.SCHEMA, kind='compiler', source=self.source, version=version, mathlib=self.mathlib,
                     targets={self.name: dict(old[self.name], shard='D5')}, shards={'D5': row})
        self.remote.publication_layout.return_value = dict(
            index, compiler_dag={'environment': cache.compiler_environment(self.root)})
        self.write_dependency_pin('d' * 40)
        return index

    def test_pin_and_source_update_seed_by_name_in_matching_environment(self):
        from lean_module_remote import COMPILER_PLAN
        index = self.release_before_pin_update()
        _, current = cache.checkout_targets(self.root)
        self.assertEqual(index['targets'][self.name]['key'], current[self.name]['key'])
        (self.root / self.module.source).write_text('def a := 2\n')
        with patch.object(cache, 'restore_shard', return_value={self.name}) as shard:
            stats = cache.restore_published(self.root, index, [self.name], self.remote, self.root / 'build')
            self.assertEqual(stats, dict(requested=1, restored=0, source=self.source))
            self.remote.publication_layout.assert_not_called()
            shard.assert_not_called()

            stats = cache.restore_published(self.root, index, [self.name], self.remote, self.root / 'build',
                                            lake_seed=True)
            self.assertEqual(stats, dict(requested=1, restored=0, source=self.source, compiler_seeded=1))
            self.remote.publication_layout.assert_called_once_with(index['version'], COMPILER_PLAN)
            self.remote.download.assert_called_once()
            self.assertEqual(shard.call_args.kwargs['lake_seeds'], {self.name})

    def test_component_checks_exact_requested_root_before_install_and_can_be_reverted(self):
        index = self.release_before_pin_update()
        directory = self.root / 'component'
        guard = Mock(side_effect=ValueError('component rejected'))
        destination = self.root / 'build'
        with patch.dict(cache.os.environ, {'TRURETURING_COMPILER_CACHE_COMPONENT': str(directory)}), \
             patch.object(cache.runpy, 'run_path', return_value={'admit_staged': guard}) as load, \
             patch.object(cache, 'restore_shard', return_value={self.name}) as install:
            with self.assertRaisesRegex(ValueError, 'component rejected'):
                cache.restore_published(self.root, index, [self.name], self.remote, destination, 'compiler')
            load.assert_called_once_with(str(directory / 'restore.py'))
            self.assertEqual(len(guard.call_args.args), 7)
            self.assertEqual(guard.call_args.args[1:3], (self.name, self.modules[self.name].source))
            install.assert_not_called()
            guard.side_effect = None
            self.assertEqual(cache.restore_published(
                self.root, index, [self.name], self.remote, destination, 'compiler')['restored'], 1)
            self.assertEqual(guard.call_count, 2)
            with patch.dict(cache.os.environ, {'TRURETURING_COMPILER_CACHE_COMPONENT': ''}):
                self.assertEqual(cache.restore_published(
                    self.root, index, [self.name], self.remote, destination, 'compiler')['restored'], 1)
            self.assertEqual(guard.call_count, 2)
            self.assertEqual(install.call_count, 2)

    def test_seed_requires_the_published_plan_and_matching_environment(self):
        index = self.release_before_pin_update()
        (self.root / self.module.source).write_text('def changed := 2\n')
        saved = self.remote.publication_layout.return_value
        toolchain, partitions, override = saved['compiler_dag']['environment']
        mismatches = ([toolchain + '-different', partitions, override], [toolchain, [self.mathlib + '/linux-x64'], override],
                      [toolchain, [p.replace(self.mathlib, 'e' * 40) for p in partitions], override],
                      [toolchain, partitions, 'custom'])
        plans = [None, dict(saved, source='f' * 40)]
        plans.extend(dict(saved, compiler_dag={'environment': environment}) for environment in mismatches)
        for plan in plans:
            with self.subTest(plan=plan), patch.object(cache.sys, 'stderr', io.StringIO()):
                self.remote.publication_layout.return_value = plan
                stats = cache.restore_published(self.root, index, [self.name], self.remote, self.root / 'build',
                                                lake_seed=True)
                self.assertEqual(stats, dict(requested=1, restored=0, source=self.source, compiler_seeded=0))
        self.remote.download.assert_not_called()

    def test_historical_seed_uses_v1_plan_only_for_pre_verification_indexes(self):
        from lean_module_remote import COMPILER_PLAN
        index = self.release_before_pin_update()
        saved = self.remote.publication_layout.return_value

        def publication_layout(version, name):
            self.assertEqual(version, index['version'])
            return saved if name == 'compiler-plan-v1.json' else None

        self.remote.publication_layout.side_effect = publication_layout
        self.assertTrue(cache.seed_environment_matches(self.root, index, self.remote))
        self.assertEqual([call.args[1] for call in self.remote.publication_layout.call_args_list],
                         [COMPILER_PLAN, 'compiler-plan-v1.json'])
        self.remote.publication_layout.reset_mock()
        self.assertFalse(cache.seed_environment_matches(self.root, dict(index, compiler_imports_verified=1), self.remote))
        self.remote.publication_layout.assert_called_once_with(index['version'], COMPILER_PLAN)

    def test_default_kind_keeps_exact_reports_and_counts_seeds_separately(self):
        index = self.release_before_pin_update()
        exact = 'D5.Report'
        modules = {name: replace(self.module, report=True) for name in (self.name, exact)}
        excluded = {
            'D5.Aux': replace(self.module, package='regInspector'),
            'D5.Plugin': replace(self.module, plugin_input=True),
            'D5.Paired': replace(self.module, extra_builds=(Path('omega-strict'),)),
            'D5.Shared': replace(self.module, shared_builds=(Path('omega-strict'),)),
            'D5.Conditional': replace(self.module, conditional_backends=True),
        }
        modules.update(excluded)
        current = {name: dict(key='new', deps=[]) for name in modules}
        for name in (exact, self.name):
            current[name].update(compiler_input='exact' if name == exact else 'new', report_inputs=[])
        index['targets'].update({name: dict(key='old', deps=[], shard='D5') for name in excluded})
        index['targets'][exact] = dict(key='exact', deps=[], shard='D5')
        index['shards']['D5']['members'] = list(modules)
        reports = dict(schema=cache.SCHEMA, kind='report', targets={
            exact: dict(key='new', shard='D5'), self.name: dict(key='old', shard='D5')},
            shards={'D5': {'artifact_kind': 'report', 'members': [self.name, exact]}})

        def installed_members(archive, row, members, *args, **kwargs):
            return set(members) - set(kwargs.get('report_candidates', ()))

        with patch.dict(os.environ, STRATALINT_SCOPED_REPORT_DRIVER='direct'), \
             patch.object(cache, 'checkout_targets', return_value=(modules, current)), \
             patch.object(cache, 'restore_shard', side_effect=installed_members) as shard:
            for report_key, expected in [('old', [exact]), ('new', [self.name, exact])]:
                shard.reset_mock()
                reports['targets'][self.name]['key'] = report_key
                stats = cache.restore(self.root, index, list(modules), self.remote, self.root / 'build',
                                      report_index=reports, report_remote=self.remote, lake_seed=True)
                self.assertEqual(stats, dict(requested=len(modules), restored=1, source=self.source, compiler_seeded=1,
                                             compiler_restored=1, reports_requested=2, reports_restored=len(expected)))
                self.assertEqual(shard.call_args_list[0].args[2], [self.name, exact])
                self.assertEqual(shard.call_args_list[0].kwargs['lake_seeds'], {self.name})
                self.assertEqual(shard.call_args_list[1].args[2], [self.name, exact])
                staged = shard.call_args_list[1].kwargs.get('report_candidates', set())
                self.assertEqual(staged, {self.name} if report_key == 'old' else set())

    def test_cli_only_passes_the_opt_in_for_scoped_published_compiler_reads(self):
        import lean_module_remote
        remote = Mock()
        version = cache.VERSION_PREFIX + 'a' * 40
        args = ['test', 'restore', '--lake-seed']
        with patch.object(lean_module_remote, 'Remote', return_value=remote), \
             patch.object(cache, 'restore_published', return_value={'requested': 1, 'restored': 0,
                                                                  'compiler_seeded': 1}) as restore, \
             patch.object(cache.sys, 'argv', [*args, '--targets', 'D5.A', '--version', version]), \
             patch.object(cache.sys, 'stdout', io.StringIO()):
            self.assertEqual(cache.run(), 0)
            remote.published.assert_called_once_with(version)
            self.assertIs(restore.call_args.args[1], remote.published.return_value)
            self.assertTrue(restore.call_args.kwargs['lake_seed'])
            for options in ([], ['--targets', 'D5.A', '--kind', 'report'],
                            ['--targets', 'D5.A', '--kind', 'compiler', '--version', version],
                            ['--targets', 'D5.A', '--kind', 'compiler', '--version', version, '--staged']):
                with self.subTest(options=options), patch.object(cache.sys, 'argv', [*args, *options]), \
                     patch.object(cache.sys, 'stderr', io.StringIO()), self.assertRaises(SystemExit) as error:
                    cache.run()
                self.assertEqual(error.exception.code, 2)
            targets = self.root / 'targets.txt'
            targets.write_text('')
            with patch.object(cache.sys, 'argv', [*args, '--targets-file', str(targets)]), \
                 patch.object(cache.sys, 'stdout', io.StringIO()) as output:
                self.assertEqual(cache.run(), 0)
                self.assertEqual(json.loads(output.getvalue()), {'requested': 0, 'restored': 0, 'compiler_seeded': 0})
            remote.staged_index.assert_not_called()
            restore.assert_called_once()


class CompilerDispatchWidth(unittest.TestCase):
    def test_coherent_resume_returns_the_receipts_used_to_select_pending_work(self):
        key = 'a' * 64
        members = ['D5.A']
        remote = MemoryRemote()
        plan = dict(kind='compiler', targets={'D5.A': dict(key='input', shard='D5')},
                    lanes=[['D5']], inherited={}, shards={'D5': dict(key='shard', fingerprint=key, members=members)},
                    compiler_dag=dict(units={key: dict(members=members, deps=[])}, seeds=dict(rows={}, owners={})))
        with tempfile.TemporaryDirectory() as tmp, patch.object(remote, 'cache_entries', wraps=remote.cache_entries) as scans:
            resume = Path(tmp) / 'plan.json'
            for coherent in (False, True):
                plan['compiler_dag']['coherent'] = coherent
                for path in (None, resume):
                    with self.subTest(coherent=coherent, resume=path is not None):
                        scans.reset_mock()
                        pending = cache.pending_compiler_shards(plan, remote, resume_plan=path)
                        self.assertEqual(scans.call_count, int(coherent))
                        if coherent and path is not None:
                            self.assertEqual(pending.pop('receipts'), {})
                        self.assertEqual(pending, dict(lanes=[0], units=[key], lane_units={0: [key]}))
            sha = hashlib.sha256(b'unit').hexdigest()
            remote.unit_artifacts[key, sha] = b'unit'
            scans.reset_mock()
            pending = cache.pending_compiler_shards(plan, remote, resume_plan=resume)
            scans.assert_called_once_with('unit')
            self.assertEqual(pending['receipts'][key]['sha256'], sha)
            self.assertEqual(json.loads(resume.read_bytes()), plan)

    def test_dispatched_frontier_uses_configured_slots_and_reserves_the_basis_group(self):
        foundation = {'OmegaInit.Base', 'OmegaInit.Step'}
        graph = {**{f'D5.Ready{i}': set() for i in range(501)},
                 'OmegaInit.Base': set(), 'OmegaInit.Step': {'OmegaInit.Base'}}
        for capacity in (64, 500, 800):
            groups = group_units(graph, graph.keys(), foundation, capacity, graph)
            self.assertEqual(groups[0], sorted(foundation))
            self.assertEqual(len(groups), min(capacity, 502))
            self.assertCountEqual([n for group in groups for n in group], graph)
            sizes = [len(g) for g in groups[1:]]
            self.assertLessEqual(max(sizes) - min(sizes), 1)

    def test_only_the_matrix_publication_has_a_256_worker_limit(self):
        import lean_module_remote as transport
        from lean_release_test_service import Service
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'lean-toolchain').write_text('leanprover/lean4:v4.35.0')
            modules = {f'M{i}': Module('test', Path(f'M{i}.lean'), Path('.')) for i in range(501)}
            targets = {n: {'key': hashlib.sha256(n.encode()).hexdigest(), 'deps': []} for n in modules}
            checkpoints = MemoryRemote()
            params = ('a' * 40, 'b' * 40, targets, None, checkpoints, 2**20)
            with patch.object(cache, 'compiler_environment', return_value=[]):
                plan = cache.make_plan(*params, 500, mathlib_version='v1', kind='compiler', compiler_dag=True,
                                       modules=modules, root=root)
            self.assertEqual(len(plan['lanes']), 500)
            self.assertEqual(len(plan['compiler_dag']['units']), 500)
            self.assertCountEqual([s for lane in plan['lanes'] for s in lane], modules.keys())
            # Exercise the deployed worker CLI through its real Release transport.
            name, = plan['lanes'][499]
            key = next(k for k, u in plan['compiler_dag']['units'].items() if u['members'] == [name])
            (root / 'lakefile.toml').write_text(f'name = "test"\n[[lean_lib]]\nname = "{name}"\n')
            (root / modules[name].source).write_text('def result := 1\n')
            cache.write(root/'plan.json', plan)
            cache.write(root/'assigned.json', [key])
            cache.write(root/'empty.json', {})

            def invoke(command, *args):
                argv = ['cache', '--repository', str(root), command, '--plan', str(root/'plan.json'), *map(str, args)]
                with patch.object(cache.sys, 'argv', argv):
                    return cache.run()

            def lake_build(_root, targets, no_build=False):
                subprocess.run(['lake', 'build', *targets], cwd=root, check=True, capture_output=True)

            self.enterContext(patch.object(cache.compiler, 'checkout', return_value=plan['source']))
            self.enterContext(patch.object(cache, 'compiler_environment', return_value=[]))
            self.enterContext(patch.object(cache.compiler, 'lake_build', lake_build))
            with patch.object(transport, 'Remote', return_value=checkpoints):
                self.assertEqual(invoke('compiler-units', '--assignment', root/'assigned.json',
                                        '--receipts', root/'empty.json', '--output', root/'units.json'), 0)
            shutil.rmtree(root / PROJECT_BUILD)
            service = Service()
            self.enterContext(patch.object(transport, 'GitHubHTTP', return_value=service))
            self.enterContext(patch.object(transport, 'publisher'))
            self.enterContext(patch.object(transport.Remote, 'actions', return_value=False))
            def read_unit(operation, kind, cache_id, sha, size, path):
                self.assertEqual((operation, kind), ('get', 'unit'))
                path.write_bytes(checkpoints.unit_artifacts[cache_id, sha])
                return True
            self.enterContext(patch.object(transport.Remote, 'compiler_cache', staticmethod(read_unit)))
            planner = transport.Remote(root)
            planner.save_publication_layout(plan['version'], plan, transport.COMPILER_PLAN)
            with patch.object(transport, 'CAPACITY', 1):
                self.assertEqual(invoke('worker', '--lane', 499, '--receipts', root/'units.json',
                                        '--output', root/'physical'), 0)
            self.assertEqual(json.loads((root/'physical/worker.json').read_bytes()), dict(compiled_modules=0, saved_shards=1))
            overflow = plan['version'] + '-part-501'
            self.assertEqual(len(service.releases[overflow]['assets']), 1)
            self.assertEqual([r['group'] for r in planner.physical_checkpoints(plan)], [name])
            report = transport.Remote(root, kind='report')
            self.assertFalse(report.accepts_tag(overflow))
            worker_args = ['--lane', 499, '--receipts', root/'units.json', '--output', root/'physical']
            for kind in ('compiler', 'report'):
                matrix = dict(plan, kind=kind)
                del matrix['compiler_dag']
                cache.write(root/'plan.json', matrix)
                with self.assertRaisesRegex(ValueError, 'invalid module Release lane'):
                    invoke('worker', *worker_args)
            for kind in ('report', 'compiler', None):
                with self.assertRaisesRegex(ValueError, 'matrix limit'):
                    cache.make_plan(*params, 257, mathlib_version='v1', kind=kind)
            with self.assertRaisesRegex(ValueError, 'positive integer'):
                cache.make_plan(*params, 0, mathlib_version='v1', kind='compiler', compiler_dag=True)


class ColdReportShards(unittest.TestCase):
    def test_saved_parents_and_split_children_survive_replanning(self):
        # Warm is an unchanged report. Compiler has no report to extract.
        targets = {n: {'key': n, 'deps': [], 'report_inputs': [n]} for n in
                   ('D5.A.One', 'D5.A.Two', 'D5.B', 'D5.C', 'D5.Warm',
                    'Reg.A', 'Reg.B', 'Reg.C', 'Edge.A', 'Edge.B', 'Edge.Warm')}
        targets['D5.Compiler'] = {'key': 'compiler', 'deps': []}
        remote = MemoryRemote()

        def plan(source, inputs, base=None):
            return cache.make_plan(source, 'm', inputs, base, remote, cache.DEFAULT_CAPACITY, 2,
                                   mathlib_version='v1')

        with patch.object(cache, 'MAX_COLD_REPORTS_PER_SHARD', 100):
            original = plan('old', targets)
            for row in original['shards'].values():
                remote.rows[row['fingerprint']] = dict(row, bytes=128, version=original['version'])
            base = cache.finish(original, remote)
        current = {n: dict(row, key='changed-' + n) if 'report_inputs' in row and not n.endswith('.Warm')
                   else row for n, row in targets.items()}
        with patch.object(cache, 'MAX_COLD_REPORTS_PER_SHARD', 100):
            unsplit = plan('new', current, base)
        # Reg was already uploaded by a worker from the old plan.
        reg = dict(unsplit['shards']['Reg'], bytes=256, version=unsplit['version'])
        remote.rows[reg['fingerprint']] = reg
        with patch.object(cache, 'MAX_COLD_REPORTS_PER_SHARD', 2):
            first = plan('new', current, base)
            self.assertEqual(first['inherited'], {'Reg': reg})
            self.assertEqual(first['shards'].keys(), {'D5', 'D5.A', 'Reg', 'Edge'})
            self.assertEqual(first['shards']['Edge'], unsplit['shards']['Edge'])
            self.assertEqual(first['shards']['D5']['members'], ['D5.B', 'D5.C', 'D5.Compiler', 'D5.Warm'])
            self.assertEqual(len(first['lanes']), 2)
            self.assertEqual(first, plan('new', dict(reversed(current.items())), base))

            # The byte-size check further split D5.A. One child completed before interruption.
            members = first['shards']['D5.A']['members']
            remote.save_split(first, 'D5.A', {n: [n] for n in members})
            parts = cache.expanded(first, remote.splits(first))
            done = parts['shards']['D5.A.One']
            remote.rows[done['fingerprint']] = dict(done, bytes=128, version=first['version'])
            retry = plan('new', current, base)
            self.assertEqual(retry['shards'], parts['shards'])
            self.assertEqual(retry['inherited'].keys(), {'Reg', 'D5.A.One'})
            self.assertCountEqual([n for lane in retry['lanes'] for n in lane], ['Edge', 'D5', 'D5.A.Two'])
            with self.assertRaisesRegex(ValueError, 'planned shards unavailable'):
                cache.finish(first, remote)
            for row in retry['shards'].values():
                remote.rows.setdefault(row['fingerprint'], dict(row, bytes=128, version=first['version']))
            finished = cache.finish(first, remote)
            self.assertEqual(cache.finish(retry, remote), finished)
            self.assertCountEqual([n for r in finished['shards'].values() for n in r['members']], targets)
            self.assertEqual(plan('later', current, finished)['lanes'], [])


class SeedArchiveBudget(unittest.TestCase):
    def test_eviction_preserves_hot_archives_and_handles_scratch_downloads(self):
        with tempfile.TemporaryDirectory() as folder:
            directory = Path(folder)
            retained = SeedShardArchives(directory)
            retained.capacity = 32
            retained.reserve = 64
            scratch = directory / 'download'
            def fetch(name, size, *, failure=False):
                row = dict(key=name, asset=name, version='v1', sha256=name, bytes=size)
                def download(_, output):
                    if failure:
                        raise FileNotFoundError(name)
                    output.write_bytes(name.encode() * size)
                return retained.get(row, download, scratch)
            with patch.object(shutil, 'disk_usage', return_value=SimpleNamespace(free=4096)):
                first = fetch('a', 16)
                second = fetch('b', 16)
                self.assertEqual(fetch('a', 16, failure=True), first)
                with self.assertRaises(FileNotFoundError):
                    fetch('d', 33, failure=True)
                self.assertEqual(fetch('d', 33), scratch)
                self.assertEqual(fetch('c', 16).read_bytes(), b'c' * 16)
                self.assertFalse(second.exists())
                self.assertEqual(first.read_bytes(), b'a' * 16)
                self.assertEqual((retained.hits, retained.reused_bytes), (1, 16))
            with patch.object(shutil, 'disk_usage', return_value=SimpleNamespace(free=0)):
                self.assertEqual(fetch('a', 16), scratch)
                self.assertFalse(first.exists())
                self.assertEqual(retained.bytes, 0)


class ModuleReleases(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.pin = '1' * 40
        self.version = 'v4.35.0'
        self.source = 'a' * 40
        self.remote = MemoryRemote()
        self.remote.root = self.root
        self.modules = {}
        shutil.copyfile(Path(__file__).resolve().parents[3] / 'lean-toolchain', self.root / 'lean-toolchain')
        self.cfg = self.root / 'lakefile.toml'
        self.cfg.write_text('name = "trureturing"\n[[lean_lib]]\nname = "D5"\n[[lean_lib]]\nname = "Other"\n')
        for name, body in [('D5.A', 'def valueA := 1'), ('D5.B', 'def valueB := 7'),
                           ('D5.C', 'import D5.A\ndef valueC := valueA'),
                           ('Other.Auditor', 'def irrelevant := 0')]:
            source = Path(*name.split('.')).with_suffix('.lean')
            self.modules[name] = Module('trureturing', source, Path('.'))
            path = self.root / source
            path.parent.mkdir(exist_ok=True)
            path.write_text(body + '\n')
        self.lake('update')
        self.enterContext(patch.object(cache.inventory, 'workspace_modules', return_value=self.modules))
        self.enterContext(patch.object(cache, 'seed_partitions', side_effect=lambda _: [self.pin + '/linux-arm64']))
        self.enterContext(patch.object(cache.compiler, 'checkout', side_effect=lambda _: self.source))
        self.enterContext(patch.object(cache.compiler, 'compile_roots', side_effect=self.compile))
        self.enterContext(patch.object(cache.shutil, 'disk_usage', return_value=shutil._ntuple_diskusage(1, 1, 8*1024**3)))
        self.compiled = []

    def lake(self, *args):
        return subprocess.run(['lake', *args], cwd=self.root, check=True, text=True, capture_output=True)

    def compile(self, _, modules, names):
        self.compiled.append(names)
        self.lake('build', *['+' + n + ':leanArts' for n in names])

    def test_keys_follow_reachable_package_inputs(self):
        manifest = self.root / 'lake-manifest.json'
        config = self.cfg.read_text()
        self.modules['D5.D'] = Module('trureturing', Path('D5/D.lean'), Path('.'))
        (self.root / 'D5/D.lean').write_text('import D5.B\n')
        (self.root / 'D5/B.lean').write_text('module\npublic import Fixture.External\n')
        before = json.loads(manifest.read_text())
        def keys(rev, *, pretty=False, extra=''):
            packages = [{'name': 'fixture', 'type': 'git', 'url': 'https://example.com/fixture',
                         'rev': rev}, {'name': 'other', 'type': 'git', 'rev': 'e' * 40}]
            manifest.write_text(json.dumps(dict(before, packages=packages[::-1] if pretty else packages),
                                           indent=2 if pretty else None))
            self.cfg.write_text(config + f'\n[[require]]\nname="fixture"\ngit="https://example.com/fixture"\nrev="{rev}"\n' + extra)
            return {n: target['key'] for n, target in cache.checkout_targets(self.root)[1].items()}
        old = keys('c' * 40)
        self.assertEqual(old, keys('c' * 40, pretty=True))
        new = keys('d' * 40)
        self.assertEqual({n for n in old if old[n] != new[n]}, {'D5.B', 'D5.D'})
        changed_config = keys('d' * 40, extra='\n[leanOptions]\nautoImplicit=false\n')
        self.assertNotEqual(new['D5.A'], changed_config['D5.A'])

    def test_mathlib_and_omega_imports_use_the_resolved_release(self):
        url = 'https://github.com/the-omega-institute/omegamath'
        (self.root / 'Meta').mkdir()
        (self.root / 'src/D5Checks').mkdir(parents=True)
        (self.root / 'src/D5Checks/host_lake.py').touch()
        (self.root / 'D5/A.lean').write_text('import Batteries.Tactic.OpenPrivate\n')
        (self.root / 'D5/B.lean').write_text('import OmegaMath.Algebra\n')
        config = self.cfg.read_text()
        manifest = self.root / 'lake-manifest.json'
        def keys(omega, upstream, *, plugin=False):
            (self.root / 'Meta/omegamath-release.json').write_text(json.dumps(
                {'repository': 'the-omega-institute/omegamath', 'source': omega}))
            manifest.write_text(json.dumps({'packages': [
                {'name': 'omegamath', 'type': 'git', 'url': url, 'rev': omega},
                {'name': 'batteries', 'type': 'git', 'rev': upstream}]}))
            library = config.replace('name = "D5"', 'name = "D5"\nplugins = ["@native/reader"]') if plugin else config
            self.cfg.write_text(library + f'\n[[require]]\nname="omegamath"\ngit="{url}"\nrev="{omega}"\n')
            return {n: t['key'] for n, t in cache.checkout_targets(self.root)[1].items()}
        initial = keys('a' * 40, 'b' * 40)
        changed = keys('c' * 40, 'b' * 40)
        self.assertEqual({n for n in changed if initial[n] != changed[n]}, {'D5.B'})
        self.assertNotEqual(changed['D5.C'], keys('c' * 40, 'd' * 40)['D5.C'])
        self.assertNotEqual(keys('a' * 40, 'b' * 40, plugin=True)['D5.A'],
                            keys('c' * 40, 'b' * 40, plugin=True)['D5.A'])

    def plan(self, base=None, capacity=cache.DEFAULT_CAPACITY):
        _, targets = cache.checkout_targets(self.root)
        return cache.make_plan(self.source, self.pin, targets, base, self.remote, capacity, 2, mathlib_version=self.version, kind='compiler')

    def workers(self, plan):
        receipts = None
        compiled = 0
        if 'compiler_dag' in plan:
            units = plan['compiler_dag']['units']
            receipts = self.remote.compiler_receipts(plan)
            keys = sorted(units, key=lambda k: -units[k]['rank'])
            _, _, compiled, receipts = assigned_units(self.root, plan, keys, receipts, self.remote,
                                                       worker_modules(self.root, plan['compiler_dag']), self.root/'units')
        results = [cache.work(self.root, plan, i, self.remote, self.root/'receipts', receipts=receipts)
                   for i in range(len(plan['lanes']))]
        if compiled:
            results[0]['compiled_modules'] += compiled
        return results

    def dag_plan(self, workers=2, base=None):
        modules, targets = cache.checkout_targets(self.root)
        return cache.make_plan(self.source, self.pin, targets, base, self.remote, cache.DEFAULT_CAPACITY,
                               workers, mathlib_version=self.version, kind='compiler', compiler_dag=True,
                               prepare_release=True, modules=modules, root=self.root)

    def test_assignment_reuses_seed_archive_for_different_prerequisites(self):
        previous = self.plan()
        self.workers(previous)
        base = cache.finish(previous, self.remote)
        self.source = 'b' * 40
        for parent in ('A', 'B'):
            path = Path('D5') / f'Use{parent}.lean'
            self.modules[f'D5.Use{parent}'] = Module('trureturing', path, Path('.'))
            (self.root / path).write_text(f'import D5.{parent}\ndef use{parent} := value{parent}\n')
        plan = self.dag_plan(workers=8, base=base)
        dag = plan['compiler_dag']
        self.assertEqual(len(dag['units']), 2)
        result = []
        output = self.root / 'units'
        for free, calls in ((5 * 1024**3, 2), (8 * 1024**3, 1)):
            shutil.rmtree(self.root / PROJECT_BUILD)
            with patch.object(cache.shutil, 'disk_usage', return_value=shutil._ntuple_diskusage(0, 0, free)), \
                    patch.object(self.remote, 'download', wraps=self.remote.download) as download:
                result.append(assigned_units(self.root, plan, list(dag['units']), {}, self.remote,
                                             worker_modules(self.root, dag), output)[3])
                self.assertEqual(download.call_count, calls)
            self.assertEqual(list(output.iterdir()), [])
        self.assertEqual(result[0], result[1])

    def test_static_plan_checks_a_recovered_intermediary_after_its_ancestor(self):
        from lean_module_dag import decode_scope
        graph = {'D5.A': [], 'D5.B': ['D5.A'], 'D5.C': ['D5.B'], 'D5.D': []}
        targets = {n: dict(key=n, deps=parents) for n, parents in graph.items()}
        modules = dict(self.modules, **{'D5.D': Module('trureturing', Path('D5/D.lean'), Path('.'))})
        # A prior partial unit supplies just the intermediary.
        recovery = dict(targets={'D5.B': dict(key='D5.B', shard='warm')}, shards={
            'warm': dict(version='actions-cache', asset='warm', sha256='1' * 64, members=['D5.B'])})
        with patch.object(self.remote, 'compiler_seeds', return_value=recovery):
            plan = cache.make_plan(self.source, self.pin, targets, None, self.remote, cache.DEFAULT_CAPACITY,
                                   2, mathlib_version=self.version, kind='compiler', compiler_dag=True,
                                   modules=modules, root=self.root)
        dag = plan['compiler_dag']
        owner = {n: k for k, unit in dag['units'].items() for n in unit['members']}
        self.assertIn('D5.B', dag['seeds']['owners'])
        if owner['D5.C'] != owner['D5.B']:
            self.assertEqual(dag['units'][owner['D5.C']]['deps'], [owner['D5.B']])
        if owner['D5.A'] != owner['D5.B']:
            self.assertEqual(dag['units'][owner['D5.B']]['deps'], [owner['D5.A']])
        restore = dag['units'][owner['D5.C']]['restore']
        self.assertEqual(decode_scope(restore, dag['names']), {'D5.A', 'D5.B'} - set(dag['units'][owner['D5.C']]['members']))

    def test_plan_repairs_inherited_shards_before_promoting_even_when_all_sources_match(self):
        import lean_module_dag as dag
        from lean_module_remote import CompilerCacheMiss
        build = self.root / PROJECT_BUILD
        (self.root / 'D5/A.lean').write_text('def valueA : Nat := 1\n')
        (self.root / 'D5/B.lean').write_text('import D5.A\ndef valueB := valueA\n')
        (self.root / 'D5/C.lean').write_text('import D5.B\ndef valueC := valueB\n')
        self.lake('build', '+D5.C:leanArts')
        paths = cache.inventory.lean_artifact_paths('D5.B', self.modules['D5.B'])
        stale = {p: (build / p).read_bytes() for p in paths if (build / p).is_file()}
        (self.root / 'D5/A.lean').write_text('def valueA : String := "new"\n')
        self.lake('build', '+D5.C:leanArts')
        modules, targets = cache.checkout_targets(self.root)
        for layout in ({'D5': list(targets)}, {n: [n] for n in targets}):
            with self.subTest(groups=len(layout)):
                self.source = 'a' * 40
                for path, data in stale.items():
                    (build / path).write_bytes(data)
                self.remote = MemoryRemote()
                self.remote.root = self.root
                previous = {'source': '0' * 40, 'version': cache.VERSION_PREFIX + '0' * 40,
                            'mathlib': self.pin, 'kind': 'compiler', 'targets': {}, 'shards': {}}
                for name, members in layout.items():
                    row = cache.shard_row(self.pin, self.version, targets, name, members, kind='compiler')
                    archive = self.root / 'historical.tar.gz'
                    packed = pack_shard(self.root, modules, members, archive, row['fingerprint'], kind='compiler')
                    row.update(packed, version=previous['version'])
                    self.remote.assets[row['version'], row['asset']] = archive.read_bytes()
                    previous['shards'][name] = row
                    previous['targets'].update({n: dict(targets[n], shard=name) for n in members})
                # A previous plan finished B before C ran. Replan with B and C in one unit.
                with patch.object(dag, 'UNIT_LIMIT', 1):
                    first = self.dag_plan(base=previous)
                first_dag = first['compiler_dag']
                b_key = next(k for k, u in first_dag['units'].items() if u['members'] == ['D5.B'])
                shutil.rmtree(build)
                _, _, built, receipts = assigned_units(self.root, first, [b_key], {}, self.remote,
                                                       dict(modules), self.root/'units')
                self.assertEqual(built, 1)
                # The published checkpoint must not change its own address on restart.
                with patch.object(dag, 'UNIT_LIMIT', 1):
                    restart = self.dag_plan(base=previous)
                self.assertEqual(restart['compiler_dag']['units'], first_dag['units'])
                self.assertEqual(self.remote.compiler_receipts(restart), receipts)
                self.source = 'b' * 40
                with patch.object(self.remote, 'compiler_seeds', wraps=self.remote.compiler_seeds) as lookup:
                    plan = self.dag_plan(base=previous)
                lookup.assert_called_once()
                self.assertEqual(set(lookup.call_args.args[0]['targets']), {'D5.B', 'D5.C'})
                seeds = plan['compiler_dag']['seeds']
                self.assertEqual(seeds['rows'][seeds['owners']['D5.B']]['sha256'], receipts[b_key]['sha256'])
                prior_b = previous['shards'][previous['targets']['D5.B']['shard']]
                self.assertEqual(seeds['rows'][seeds['fallbacks']['D5.B']]['sha256'], prior_b['sha256'])
                self.assertEqual(len(plan['compiler_dag']['units']), 1)
                scheduled = {n for row in plan['compiler_dag']['units'].values() for n in row['members']}
                self.assertEqual(scheduled, {'D5.B', 'D5.C'})
                self.assertFalse(any('D5.B' in row['members'] for row in plan['inherited'].values()))
                shutil.rmtree(build)
                # Evict the candidate in the split-shard case. The worker can still
                # validate the prior release against the chosen upstream A.
                def download(row, path):
                    if len(layout) > 1 and row.get('cache_id') == receipts[b_key]['cache_id']:
                        raise CompilerCacheMiss(b_key)
                    MemoryRemote.download(self.remote, row, path)
                with patch.object(self.remote, 'download', side_effect=download) as fetch:
                    result = self.workers(plan)
                fallback = seeds['rows'][seeds['fallbacks']['D5.B']]
                if len(layout) > 1:
                    self.assertIn(fallback['sha256'], [call.args[0]['sha256'] for call in fetch.call_args_list])
                self.assertEqual(sum(r['compiled_modules'] for r in result), int(len(layout) > 1))
                index = cache.finish(plan, self.remote)
                shutil.rmtree(build)
                self.assertEqual(cache.restore(self.root, index, ['D5.C'], self.remote, build,
                                               kind='compiler')['restored'], 3)
                self.lake('--no-build', 'build', '+D5.C:leanArts')
                with patch.object(self.remote, 'compiler_evidence', side_effect=AssertionError('rescanned warm release')), \
                     patch.object(self.remote, 'compiler_seeds', side_effect=AssertionError('rescanned checkpoint cache')):
                    self.assertEqual(self.dag_plan(base=index)['lanes'], [])

    def test_assigned_diamond_across_jobs_uses_only_its_receipts(self):
        from lean_module_remote import CompilerCacheMiss
        (self.root / 'D5/B.lean').write_text('import D5.A\ndef valueB := valueA+2\n')
        (self.root / 'D5/D.lean').write_text('import D5.B\nimport D5.C\ndef valueD := valueB+valueC\n')
        self.modules['D5.D'] = Module('trureturing', Path('D5/D.lean'), Path('.'))
        plan = self.dag_plan(workers=3)
        dag = plan['compiler_dag']
        units = dag['units']
        own = {n: k for k, row in units.items() for n in row['members']}
        a, b, c, d = (own['D5.' + n] for n in 'ABCD')
        self.assertEqual(set(units[d]['deps']), {b,c})
        # Persisted queue/part metadata has no bearing on explicit assignments.
        for unit in units.values():
            unit.update(queue=17, part=10000000)
        def job(keys, receipts):
            built = self.root / PROJECT_BUILD
            if built.exists():
                shutil.rmtree(built)
            return assigned_units(self.root, plan, keys, receipts, self.remote, worker_modules(self.root, dag),
                                  self.root/'units')[3]
        with self.assertRaisesRegex(ValueError, 'prerequisite'):
            job([d], {})
        receipt_a = job([a], {})
        self.assertEqual(set(receipt_a), {a})
        with self.assertRaisesRegex(ValueError, 'receipt differs'):
            job([b], {a: dict(receipt_a[a], members=['D5.D'])})
        siblings = job([b,c], receipt_a)
        self.assertEqual(set(siblings), {b,c})
        received = {**receipt_a, **siblings}
        # A is no longer present in the cache when D needs its transitive imports.
        download = self.remote.download
        def get(row, path):
            if row['fingerprint'] == a:
                raise CompilerCacheMiss(a)
            download(row, path)
        with patch.object(self.remote, 'download', side_effect=get), self.assertRaises(CompilerCacheMiss):
            job([d], received)
        final = job([d], received)
        self.assertEqual(set(final), {d})
        self.assertEqual(set(cache.pending_compiler_shards(plan, self.remote)['units']), set(units))
        shutil.rmtree(self.root / PROJECT_BUILD)
        cache.work(self.root, plan, 0, self.remote, self.root/'assembled', receipts={**received, **final})
        self.assertEqual(cache.pending_compiler_shards(plan, self.remote), dict(lanes=[], units=[], lane_units={}))
        self.assertEqual(set(cache.finish(plan, self.remote)['targets']), set(own))

    def test_late_checkpoint_uses_exact_prerequisites_and_survives_eviction(self):
        from lean_module_remote import CompilerCacheMiss
        plan = self.dag_plan(workers=4)
        dag = plan['compiler_dag']
        units = dag['units']
        key = next(k for k in units if 'D5.C' in units[k]['members'])
        parents = sorted(set(units[key]['deps']), key=lambda k: -units[k]['rank'])

        def run(keys, received):
            shutil.rmtree(self.root / PROJECT_BUILD, ignore_errors=True)
            return assigned_units(self.root, plan, keys, received, self.remote,
                                  worker_modules(self.root, dag), self.root / 'units')

        prerequisites = run(parents, {})[3]
        expected = run([key], prerequisites)[3]
        cache_id = expected[key]['cache_id']
        address = self.remote.cache_entries('unit')[cache_id]
        with patch.dict(os.environ, LEAN_COMPILER_UNIT_LOOKUP='1'), patch.object(
                self.remote, 'lookup_compiler_unit', create=True, return_value=address) as lookup:
            self.compiled.clear()
            saves = self.remote.saves.copy()
            _, _, count, result = run([key], prerequisites)
            lookup.assert_called_once_with(cache_id)
            self.assertEqual(result, expected)
            self.assertEqual((count, self.compiled, self.remote.saves), (0, [], saves))
            self.lake('--no-build', 'build', '+D5.C:leanArts')
            lookup.reset_mock()
            run([key], {**prerequisites, **expected})
            lookup.assert_not_called()

            download = self.remote.download
            def evict(row, path):
                if row.get('cache_id') == cache_id:
                    raise CompilerCacheMiss(cache_id)
                download(row, path)

            with patch.object(self.remote, 'download', side_effect=evict):
                _, _, count, result = run([key], prerequisites)
            self.assertGreater(count, 0)
            self.assertEqual(result[key]['cache_id'], cache_id)

            # Corrupt archive bytes cannot produce a receipt or silently reuse a local target.
            data_key = cache_id, expected[key]['sha256']
            with patch.dict(self.remote.unit_artifacts, {data_key: b'corrupt'}), self.assertRaisesRegex(
                    ValueError, 'checkpoint differs|checksum'):
                run([key], prerequisites)

    def test_worker_repairs_a_stale_import_and_keeps_a_matching_consumer(self):
        from lean_module_dag import encode_scope, unit_key, unit_row

        a, b, c = 'D5.A', 'D5.B', 'D5.C'
        (self.root/'D5/A.lean').write_text('module\npublic def valueA := 1\n')
        (self.root/'D5/B.lean').write_text('module\npublic import D5.A\npublic def valueB := valueA + 3\n')
        (self.root/'D5/C.lean').write_text('module\npublic import D5.B\npublic def valueC := valueB\n')
        self.lake('build', '+D5.B:leanArts')
        seed_rows = {}
        def archive(name, version):
            path = self.root / (name + '.tar.gz')
            row = pack_shard(self.root, self.modules, [name], path, '1'*64, kind='compiler', verify_compilers=True)
            row.update(asset=path.name, version=version)
            seed_rows[name] = row
            self.remote.assets[version, path.name] = path.read_bytes()

        archive(b, 'old')
        (self.root/'D5/A.lean').write_text('module\npublic def valueA : Int := 2\n')
        self.lake('build', '+D5.C:leanArts')
        archive(a, 'selected')
        archive(c, 'selected')

        _, targets = cache.checkout_targets(self.root)
        names = [a, b, c]
        sources = {n: targets[n]['key'] for n in names}
        for same_unit in (False, True):
            with self.subTest(same_unit=same_unit):
                groups = [[b, c]] if same_unit else [[b], [c]]
                units = {}
                deps = []
                scope = 1
                for group in groups:
                    inputs = {n: sources[n] for n in group}
                    key = unit_key(self.pin, inputs, 'selected')
                    units[key] = dict(unit_row(key, group), context='selected', deps=deps,
                                      restore=encode_scope(scope), roots=[group[-1]])
                    deps = [key]
                    scope |= sum(1 << names.index(n) for n in group)
                seeds = dict(owners={n: n for n in names}, rows=seed_rows)
                dag = dict(coherent=True, units=units, names=names, seeds=seeds)
                plan = dict(compiler_dag=dag, targets=targets, version='v', mathlib=self.pin, source=self.source)
                receipts = {}
                counts = []
                for key in units:
                    shutil.rmtree(self.root / PROJECT_BUILD)
                    _, _, count, result = assigned_units(self.root, plan, [key], receipts, self.remote,
                                                          dict(self.modules), self.root/'units')
                    counts.append(count)
                    receipts.update(result)
                self.assertEqual(counts, [1] if same_unit else [1, 0])
                shutil.rmtree(self.root / PROJECT_BUILD)
                install, _, _, _ = assigned_units(self.root, plan, [], receipts, self.remote,
                                                  dict(self.modules), self.root/'assembly')
                install(set(names))
                self.lake('--no-build', 'build', '+D5.C:leanArts')

    def test_compiler_unit_and_assembly_cli_share_exact_receipts(self):
        import lean_module_remote as transport
        plan = self.dag_plan()
        root = self.root
        cache.write(root/'plan.json', plan)
        def invoke(op, *args):
            argv = ['cache', '--repository', str(root), op, '--plan', str(root/'plan.json'), *map(str,args)]
            with patch.object(cache.sys, 'argv', argv), patch.object(transport, 'Remote', return_value=self.remote):
                self.assertEqual(cache.run(), 0)
        invoke('compiler-pending-shards', '--output', root/'missing.json', '--resume-plan', root/'run.json')
        pending = json.loads((root/'missing.json').read_text())
        self.assertEqual(pending['lanes'], [0])
        self.assertEqual(set(pending['lane_units']['0']), set(pending['units']))
        cache.write(root/'assignment.json', sorted(pending['units'], key=lambda k: -plan['compiler_dag']['units'][k]['rank']))
        cache.write(root/'input.json', {})
        invoke('compiler-units', '--assignment', root/'assignment.json', '--receipts', root/'input.json',
               '--output', root/'receipt.json')
        receipts = json.loads((root/'receipt.json').read_text())
        self.assertEqual(set(receipts), set(pending['units']))
        shutil.rmtree(root / PROJECT_BUILD)
        invoke('worker', '--lane', 0, '--receipts', root/'receipt.json', '--output', root/'lane')
        self.assertGreater(json.loads((root/'lane/worker.json').read_text())['saved_shards'], 0)

    def test_resume_plan_uses_completed_physical_shard_after_cache_eviction(self):
        import lean_module_dag as dag
        with patch.object(dag, 'UNIT_LIMIT', 1):
            plan = self.dag_plan(workers=2)
        units = plan['compiler_dag']['units']
        own = {n: k for k, u in units.items() for n in u['members']}
        # The release has already published A in its physical shard. Its temporary
        # unit went away before the jobs for B and C started.
        n, key = 'D5.A', own['D5.A']
        _, _, _, receipts = assigned_units(self.root, plan, [key], {}, self.remote,
                                           worker_modules(self.root, plan['compiler_dag']), self.root/'units')
        old = receipts[key]
        from lean_module_remote import assembly_row
        from lean_module_remote import assembly_manifest, physical_row
        row = cache.shard_row(self.pin, self.version, plan['targets'], n, [n], kind='compiler')
        row = assembly_row(row, cache.digest([row['fingerprint'], [(n, old['sha256'])]]))
        archive = self.root / 'part.gz'
        provenance = assembly_manifest(plan, n, [n], receipts)
        packed = pack_shard(self.root, self.modules, [n], archive, row['fingerprint'], kind='compiler',
                            assembly=provenance)
        row.update(bytes=packed['bytes'], sha256=packed['sha256'], version=plan['version'])
        origin = dict(provenance, members=[n])
        physical = physical_row(plan, origin, row['version'], row['asset'], row['sha256'], row['bytes'])
        self.remote.assets[row['version'], row['asset']] = archive.read_bytes()
        del self.remote.unit_artifacts[old['cache_id'], old['sha256']]
        with patch.object(self.remote, 'physical_checkpoints', return_value=[physical]):
            recovered = self.remote.compiler_receipts(plan)
            self.assertEqual(set(recovered), {key})
            self.assertEqual(recovered[key]['sha256'], old['sha256'])
            shutil.rmtree(self.root / PROJECT_BUILD)
            remaining = sorted(units.keys() - {key}, key=lambda k: -units[k]['rank'])
            self.compiled.clear()
            _, _, _, produced = assigned_units(self.root, plan, remaining, recovered, self.remote,
                                               worker_modules(self.root, plan['compiler_dag']), self.root / 'units')
            self.assertNotIn(n, [name for roots in self.compiled for name in roots])
            all_rows = {**recovered, **produced}
            cache.work(self.root, plan, 0, self.remote, self.root / 'assembled', receipts=all_rows)
            self.assertEqual(set(cache.finish(plan, self.remote)['targets']), set(own))

    def test_warm_seed_evicted_after_planning_rebuilds_before_publication(self):
        first = self.dag_plan()
        self.remote.fail = 'D5'
        with self.assertRaises(InterruptedError):
            self.workers(first)
        self.remote.fail = None
        retry = self.dag_plan()
        self.assertEqual(set(retry['compiler_dag']['seeds']['owners']), set(retry['targets']))
        self.assertTrue(retry['compiler_dag']['units'])
        self.compiled.clear()
        shutil.rmtree(self.root / PROJECT_BUILD)
        self.remote.unit_artifacts.clear()
        results = self.workers(retry)
        self.assertEqual(sum(r['compiled_modules'] for r in results), 3)
        self.assertEqual(set(cache.finish(retry, self.remote)['targets']), set(retry['targets']))

    def test_partial_historical_shard_rebuilds_only_conflicting_lake_outputs(self):
        first = self.plan()
        self.workers(first)
        previous = cache.finish(first, self.remote)
        self.source = 'b' * 40
        (self.root / 'D5/C.lean').write_text('import D5.A\ndef valueC := valueA + 1\n')
        plan = self.dag_plan(workers=1, base=previous)
        seeds = plan['compiler_dag']['seeds']['owners']
        self.assertEqual(set(seeds), {'D5.A', 'D5.B', 'D5.C'})
        self.assertEqual(seeds['D5.A'], seeds['D5.B'])

        build = self.root / PROJECT_BUILD
        shutil.rmtree(build)
        self.lake('build', '+D5.C:leanArts')  # Lake builds A as a transitive prerequisite.
        artifact = build / 'lib/lean/D5/A.olean'
        good = artifact.read_bytes()
        artifact.write_bytes(good + b'corrupt')
        self.lake('build', '+D5.A:leanArts')
        self.assertEqual(artifact.read_bytes(), good + b'corrupt')
        sibling = build / 'lib/lean/D5/B.olean'
        self.assertFalse(sibling.exists())
        self.compiled.clear()
        with patch.object(self.remote, 'download', side_effect=lambda row, path: path.write_bytes(b'corrupt archive')):
            with self.assertRaisesRegex(ValueError, 'shard length or checksum mismatch'):
                self.workers(plan)
        self.assertFalse(sibling.exists())
        self.assertEqual(artifact.read_bytes(), good + b'corrupt')
        self.assertEqual(self.compiled, [])
        result = self.workers(plan)
        self.assertEqual(sum(r['compiled_modules'] for r in result), 1)
        self.assertEqual(self.compiled, [['D5.C']])
        self.assertEqual(artifact.read_bytes(), good)
        self.assertTrue(sibling.is_file())
        self.assertEqual(set(cache.finish(plan, self.remote)['targets']), set(plan['targets']))

    def test_dag_adopts_available_first_publication_frames(self):
        plan = self.dag_plan(workers=1)
        self.lake('build', '+D5.A:leanArts')
        plan['legacy'] = {'targets': {'D5.A': {}}}
        def restore(remote, index, names, destination):
            return names & index['targets'].keys()
        with patch('lean_generation_checkpoints.remote_for', return_value=object()), \
             patch.object(cache, 'restore_legacy', side_effect=restore):
            result = self.workers(plan)
        self.assertEqual(sum(r['compiled_modules'] for r in result), 2)
        self.assertCountEqual([n for call in self.compiled for n in call], ['D5.A', 'D5.B', 'D5.C'])
        self.assertEqual(len(cache.finish(plan, self.remote)['targets']), 3)

    def test_checkpoint_rejects_modified_ordinary_olean_before_upload(self):
        plan = self.dag_plan()
        def corrupt(root, modules, names):
            self.compile(root, modules, names)
            artifact = root / PROJECT_BUILD / 'lib/lean' / Path(*names[0].split('.')).with_suffix('.olean')
            with artifact.open('r+b') as stream:
                stream.seek(-1, os.SEEK_END)
                last = stream.read(1)[0]
                stream.seek(-1, os.SEEK_END)
                stream.write(bytes([last ^ 1]))
        with patch.object(cache.compiler, 'compile_roots', side_effect=corrupt):
            with self.assertRaisesRegex(ValueError, 'artifact differs from its Lake trace'):
                self.workers(plan)
        self.assertEqual(self.remote.saves, [])

    def test_exact_compiler_verifier_uses_the_frozen_source_plan_on_cold_and_warm_releases(self):
        from lean_module_remote import COMPILER_PLAN
        plan = self.dag_plan()
        self.workers(plan)
        index = cache.finish(plan, self.remote)
        for snapshot in (plan, self.dag_plan(base=index)):
            self.remote.publications[index['version'], COMPILER_PLAN] = snapshot
            with patch.object(cache, 'checkout_targets', side_effect=AssertionError('verifier reanalyzed source')):
                result = cache.restore_published(self.root, index, ['D5.C'], self.remote,
                                                 self.root / 'verified', 'compiler', exact=True)
            self.assertEqual((result['requested'], result['restored']), (2, 2))

    def test_older_unit_catalog_does_not_block_trace_verified_publication(self):
        import lean_module_dag as dag
        inputs = {'D5.A': 'x'}
        old = dag.digest(['lean-compiler-unit-v1', self.pin, sorted(inputs.items())])
        self.remote.catalogs.append(dict(mathlib=self.pin, units={old: inputs}))
        self.remote.assets['old', dag.unit_row(old, inputs)['asset']] = b'older unit'
        plan = self.dag_plan()
        self.assertNotIn('D5.A', plan['compiler_dag']['seeds']['owners'])
        self.remote.catalogs.append(dict(mathlib=self.pin, units={'0' * 64: inputs}))
        with self.assertRaisesRegex(ValueError, 'inputs differ'):
            self.dag_plan()

    def test_cross_source_reuses_matching_member_of_interrupted_unit(self):
        # A and B fit in one unit. A later edit invalidates B while A and its consumer C still match.
        original = self.dag_plan(workers=1)
        self.remote.fail = 'D5'
        with self.assertRaises(InterruptedError):
            self.workers(original)
        self.assertEqual(self.remote.compiler_seeds(original)['targets'].keys(), {'D5.A', 'D5.B', 'D5.C'})
        shutil.rmtree(self.root / PROJECT_BUILD)
        self.compiled.clear()
        self.source = 'b' * 40
        self.remote.fail = None
        (self.root / 'D5/B.lean').write_text('def valueB := 70\n')
        later = self.dag_plan()
        self.assertEqual(set(later['compiler_dag']['seeds']['owners']), {'D5.A', 'D5.C'})
        results = self.workers(later)
        self.assertEqual(sum(r['compiled_modules'] for r in results), 1)
        index = cache.finish(later, self.remote)
        self.assertEqual(cache.restore(self.root, index, None, self.remote, self.root / 'restored',
                                       kind='compiler')['restored'], 3)

    def test_report_archives_are_downloaded_before_local_validation(self):
        names = ['D5.A', 'D5.B', 'D5.C']
        targets = {name: {'key': name, 'shard': name} for name in names}
        shards = {name: {'members': [name], 'artifact_kind': 'report', 'bytes': 64} for name in names}
        index = {'schema': cache.SCHEMA, 'kind': 'report', 'targets': targets, 'shards': shards}
        current = dict(targets)
        current['D5.A'] = {'key': 'changed'}
        destination = self.root / 'restored'

        for broken in (None, 'D5.C'):
            with self.subTest(broken=broken):
                downloads = []
                restored = set()

                def download(row, archive):
                    name, = row['members']
                    downloads.append(name)
                    if name == broken:
                        raise TimeoutError('transfer deadline')
                    archive.write_text(name)

                def verify(archive, row, members, *args, **kwargs):
                    self.assertEqual(downloads, names)
                    self.assertEqual([archive.read_text()], members)
                    self.assertTrue(kwargs['projection_receipts'])
                    candidates = kwargs.get('report_candidates', set())
                    self.assertEqual(candidates, set(members) & {'D5.A'})
                    return set(members) - candidates

                with patch.object(cache, 'restore_shard', side_effect=verify):
                    args = (self.root, {}, current, index, set(names), SimpleNamespace(download=download),
                            destination, 'report')
                    if broken is None:
                        cache.restore_artifacts(*args, restored=restored, report_candidates=True)
                    else:
                        with self.assertRaisesRegex(TimeoutError, 'transfer deadline'):
                            cache.restore_artifacts(*args, restored=restored, report_candidates=True)
                self.assertEqual(restored, set(names) - {broken, 'D5.A'})

    def test_compiler_and_report_inputs_restore_independently(self):
        from lean_cache_release import report_selection
        import lean_generation_facets as facets

        old = self.plan()
        self.workers(old)
        index = cache.finish(old, self.remote)
        (self.root / 'lean-report-inputs.json').write_text('{}')
        selection = self.enterContext(patch.object(report_selection, 'Selection')).return_value
        selection.modules.return_value = {'D5.A': 'D5/A.lean'}
        utility = {'modulePath': 'D5/A.lean', 'claimModule': 'D5.B'}
        self.enterContext(patch.object(facets, 'utility_inputs', return_value={'D5/A.lean': utility}))

        with patch.object(report_selection, 'Selection', side_effect=AssertionError('compiler read report settings')):
            _, compiler_only = cache.checkout_targets(self.root)
        modules, with_reports = cache.checkout_targets(self.root, kind='report')
        self.assertTrue(modules['D5.A'].report)
        self.assertEqual(sorted(with_reports['D5.A']['report_inputs']), ['D5.A', 'D5.B'])
        self.assertEqual(index['targets']['D5.A']['key'], with_reports['D5.A']['compiler_input'])
        self.assertNotEqual(index['targets']['D5.A']['key'], with_reports['D5.A']['key'])
        self.assertEqual(index['targets']['D5.C']['key'], with_reports['D5.C']['key'])
        self.assertEqual(index['targets']['D5.A']['key'], compiler_only['D5.A']['key'])
        destination = self.root / 'restored'
        result = cache.restore(self.root, index, ['D5.C'], self.remote, destination)
        self.assertEqual((result['requested'], result['restored'], result['compiler_restored']), (2, 1, 2))
        self.assertEqual((result['reports_requested'], result['reports_restored']), (1, 0))
        self.assertEqual((result['supporting_compilers_requested'], result['supporting_compilers_restored']), (1, 1))
        self.assertTrue((destination/'lib/lean/D5/B.olean').is_file())
        self.assertTrue((destination/'lib/lean/D5/A.olean').is_file())
        self.assertFalse((destination/'lean-inspector/modules/D5.A.zip').exists())

        # The example is a consumer of the requested source and cannot be found through its imports.
        def example_scope(root, subset, *, scope_inputs):
            scope_inputs['D5/A.lean'] = ['D5.C']
            return {'D5/A.lean': utility}
        with patch.object(facets, 'utility_inputs', side_effect=example_scope):
            expanded = cache.restore(self.root, index, ['D5.A'], self.remote, self.root / 'example-scope')
            self.assertEqual(expanded['requested'], 2)
            self.assertTrue((self.root / 'example-scope/lib/lean/D5/C.olean').is_file())

        with patch.object(facets, 'utility_inputs', side_effect=FileNotFoundError('dotnet')) as reader:
            plain = cache.restore(self.root, index, ['D5.B'], self.remote, self.root / 'ordinary')
            self.assertEqual(plain['restored'], 1)
            reader.assert_not_called()
            cold = cache.restore(self.root, index, ['D5.A'], self.remote, self.root / 'compiler-seed')
            self.assertEqual((cold['reports_restored'], cold['compiler_restored']), (0, 1))

        (self.root / 'D5/B.lean').write_text('def valueB := 8')
        _, changed = cache.checkout_targets(self.root, kind='report')
        self.assertNotEqual(changed['D5.A']['key'], with_reports['D5.A']['key'])
        self.assertEqual(changed['D5.A']['compiler_input'], with_reports['D5.A']['compiler_input'])
        self.assertEqual(changed['D5.C']['key'], with_reports['D5.C']['key'])
        with patch.object(report_selection, 'REPORT_FORMAT', 'changed'):
            _, new_format = cache.checkout_targets(self.root, kind='report')
        self.assertNotEqual(new_format['D5.A']['key'], changed['D5.A']['key'])
        self.assertEqual(new_format['D5.B']['key'], changed['D5.B']['key'])

    def test_reports_publish_and_retry_from_compiler_only_artifacts(self):
        from lean_cache_release import report_selection
        import lean_generation_facets as facets
        from test_lean_module_shards import ShardCompilerTransport
        (self.root / 'lean-report-inputs.json').write_text('{}')
        selection = self.enterContext(patch.object(report_selection, 'Selection')).return_value
        selection.modules.return_value = {'D5.A': 'D5/A.lean'}
        self.enterContext(patch.object(facets, 'utility_inputs', return_value={}))
        with patch.object(facets, 'materialize', side_effect=AssertionError('compiler extracted a report')):
            original = self.plan()
            self.workers(original)
            compiler_index = cache.finish(original, self.remote)
        selection.modules.assert_not_called()
        self.assertEqual(compiler_index['kind'], 'compiler')
        report_remote = MemoryRemote()
        modules, targets = cache.checkout_targets(self.root, kind='report')
        selected = {n: r for n, r in targets.items() if 'report_inputs' in r}
        def plan():
            return cache.make_plan(self.source, self.pin, selected, None, report_remote, cache.DEFAULT_CAPACITY,
                                   2, mathlib_version=self.version, kind='report', compiler_index=compiler_index)
        reports = plan()
        self.assertEqual(reports['version'], original['version'] + '-report')
        expected = compiler_index['shards']['D5']['key'] + '-report'
        self.assertEqual(reports['shards']['D5']['key'], expected)
        self.assertEqual(reports['shards']['D5']['asset'], expected)
        self.assertNotEqual(reports['shards']['D5']['fingerprint'], compiler_index['shards']['D5']['fingerprint'])
        self.assertFalse(report_remote.indexes)
        shutil.rmtree(self.root / PROJECT_BUILD)
        def produce(root, names, inputs, *, prebuilt):
            self.assertTrue(prebuilt)
            self.assertEqual(set(inputs), {'D5.A'})
            self.assertTrue((root / PROJECT_BUILD / 'lib/lean/D5/A.olean').is_file())
            for name in names:
                # Generate the signed report bundle and its actual Lake hash/trace.
                ShardCompilerTransport.prepare_report(SimpleNamespace(root=root, build=root / PROJECT_BUILD,
                                                                     modules=modules), name)
        self.remote.published = self.remote.latest
        with patch.object(cache.compiler, 'compile_roots', side_effect=AssertionError('report compiled project modules')):
            report_remote.fail = 'D5'
            with patch.object(facets, 'materialize', side_effect=produce):
                with self.assertRaises(InterruptedError):
                    cache.work(self.root, reports, 0, report_remote, self.root / 'report-worker', compiler_remote=self.remote)
            self.assertEqual(self.remote.latest(original['version']), compiler_index)
            fresh = self.root / 'consumer-before-reports'
            self.assertEqual(cache.restore(self.root, compiler_index, ['D5.A'], self.remote, fresh)['compiler_restored'], 1)
            report_remote.fail = None
            shutil.rmtree(self.root / PROJECT_BUILD)
            with patch.object(facets, 'materialize', side_effect=produce):
                retry = plan()
                result = cache.work(self.root, retry, 0, report_remote, self.root / 'report-worker', compiler_remote=self.remote)
            self.assertEqual(result['compiled_modules'], 0)
            self.assertEqual(result['prepared_reports'], 1)
        index = cache.finish(retry, report_remote)
        self.assertEqual(index['compiler_version'], compiler_index['version'])
        self.assertEqual(index['kind'], 'report')
        self.assertEqual(index['shards']['D5']['key'], expected)
        self.assertEqual(plan()['lanes'], [])
        fresh = self.root / 'report-only'
        result = cache.restore(self.root, compiler_index, ['D5.A'], self.remote, fresh, kind='report',
                               report_index=index, report_remote=report_remote)
        self.assertEqual(result['reports_restored'], 1)
        self.assertTrue((fresh / 'lean-inspector/modules/D5.A.zip').is_file())
        self.assertFalse((fresh / 'lib/lean/D5/A.olean').exists())

    def test_rolling_report_marker_can_lag_the_compiler_and_restore_only_matching_inputs(self):
        import lean_module_remote
        from lean_cache_release import report_selection
        import lean_generation_facets as facets
        from test_lean_module_shards import ShardCompilerTransport
        (self.root / 'lean-report-inputs.json').write_text('{}')
        selection = self.enterContext(patch.object(report_selection, 'Selection')).return_value
        selection.modules.return_value = {n: 'D5/' + n[-1] + '.lean' for n in ('D5.A', 'D5.B')}
        self.enterContext(patch.object(facets, 'utility_inputs', return_value={}))
        first = self.plan()
        self.workers(first)
        compiler_a = cache.finish(first, self.remote)
        modules, targets = cache.checkout_targets(self.root, kind='report')
        selected = {n: r for n, r in targets.items() if 'report_inputs' in r}
        report_remote = MemoryRemote()
        plan = cache.make_plan(self.source, self.pin, selected, None, report_remote, cache.DEFAULT_CAPACITY,
                               2, mathlib_version=self.version, kind='report', compiler_index=compiler_a)
        self.remote.published = self.remote.latest
        def produce(root, names, inputs, *, prebuilt):
            for name in names:
                ShardCompilerTransport.prepare_report(SimpleNamespace(root=root, build=root / PROJECT_BUILD,
                                                                     modules=modules), name)
        with patch.object(facets, 'materialize', side_effect=produce):
            cache.work(self.root, plan, 0, report_remote, self.root / 'worker-A', compiler_remote=self.remote)
        reports_a = cache.finish(plan, report_remote)
        report_remote.published = report_remote.latest
        report_remote.latest = lambda: reports_a

        (self.root / 'D5/A.lean').write_text('def valueA := 67')
        self.source = 'b' * 40
        shutil.rmtree(self.root / PROJECT_BUILD)
        second = self.plan(compiler_a)
        self.workers(second)
        compiler_b = cache.finish(second, self.remote)
        with patch.object(lean_module_remote, 'Remote', return_value=report_remote):
            rolling = self.root / 'rolling'
            result = cache.restore_published(self.root, compiler_b, None, self.remote, rolling)
            self.assertEqual((result['compiler_restored'], result['reports_requested'], result['reports_restored']),
                             (3, 2, 1))
            self.assertTrue((rolling / 'lean-inspector/modules/D5.B.zip').is_file())
            self.assertFalse((rolling / 'lean-inspector/modules/D5.A.zip').exists())
            exact = cache.restore_published(self.root, compiler_b, None, self.remote, self.root / 'exact', exact=True)
            self.assertEqual((exact['compiler_restored'], exact['reports_restored']), (3, 0))
            bad = {**reports_a, 'compiler_version': compiler_b['version']}
            report_remote.latest = lambda: bad
            fallback = cache.restore_published(self.root, compiler_b, None, self.remote, self.root / 'mispaired')
            self.assertEqual((fallback['compiler_restored'], fallback['reports_restored']), (3, 0))
            self.assertIn('report publication differs', fallback['report_error'])
            with self.assertRaisesRegex(ValueError, 'report publication differs'):
                cache.restore_published(self.root, compiler_b, None, self.remote, self.root / 'strict', kind='report')
            missing = self.root / 'report-index-unavailable'
            def unavailable():
                self.assertTrue((missing / 'lib/lean/D5/B.olean').is_file())
                raise OSError('report metadata unavailable')
            report_remote.latest = unavailable
            with patch.object(cache.sys, 'stderr', new_callable=io.StringIO) as diagnostic:
                fallback = cache.restore_published(self.root, compiler_b, None, self.remote, missing)
            self.assertEqual((fallback['compiler_restored'], fallback['reports_restored']), (3, 0))
            self.assertEqual(fallback['report_error'], 'report metadata unavailable')
            self.assertIn('report metadata unavailable', diagnostic.getvalue())

    def test_first_report_publication_migrates_unchanged_zips_after_two_compiler_versions(self):
        from lean_cache_release import report_selection
        import lean_generation_facets as facets
        from test_lean_module_shards import ShardCompilerTransport
        (self.root / 'lean-report-inputs.json').write_text('{}')
        self.enterContext(patch.object(report_selection, 'Selection')).return_value.modules.return_value = {
            n: 'D5/' + n[-1] + '.lean' for n in ('D5.A', 'D5.B')}
        self.enterContext(patch.object(facets, 'utility_inputs', return_value={}))
        modules, historical = cache.checkout_targets(self.root, kind='report')
        self.compile(self.root, modules, ['D5.A', 'D5.B', 'D5.C'])
        def generate(names):
            fixture = SimpleNamespace(root=self.root, build=self.root / PROJECT_BUILD, modules=modules)
            for name in names:
                ShardCompilerTransport.prepare_report(fixture, name)
        generate(['D5.A', 'D5.B'])
        # The original producer marked compiler-only siblings in a mixed namespace.
        row = historical['D5.C']
        historical['D5.C'] = dict(row, compiler_input=row['key'], key=cache.digest(['module-report-shard', row['key']]))
        mixed_plan = cache.make_plan(self.source, self.pin, historical, None, self.remote, cache.DEFAULT_CAPACITY,
                                     2, mathlib_version=self.version)
        shard = mixed_plan['shards']['D5']
        archive = self.root / 'mixed.tar.gz'
        packed = pack_shard(self.root, modules, historical, archive, shard['fingerprint'])
        self.remote.save(mixed_plan, 'D5', archive, {**shard, **packed, 'version': mixed_plan['version']})
        mixed = cache.finish(mixed_plan, self.remote)
        self.assertNotIn('kind', mixed)
        self.remote.published = self.remote.latest
        base = mixed
        for revision in ('b', 'c'):
            self.source = revision * 40
            if revision == 'c':
                (self.root / 'D5/A.lean').write_text('def valueA := 67')
            shutil.rmtree(self.root / PROJECT_BUILD, ignore_errors=True)
            compiler = self.plan(base)
            self.workers(compiler)
            base = cache.finish(compiler, self.remote)
            self.assertEqual(base['combined_report_version'], mixed['version'])
        modules, current = cache.checkout_targets(self.root, kind='report')
        targets = {n: r for n, r in current.items() if 'report_inputs' in r}
        reports = MemoryRemote()
        plan = cache.make_plan(self.source, self.pin, targets, None, reports, cache.DEFAULT_CAPACITY,
                               2, mathlib_version=self.version, kind='report', compiler_index=base)
        shutil.rmtree(self.root / PROJECT_BUILD)
        import lean_module_remote
        with patch.object(lean_module_remote, 'Remote', return_value=reports):
            stats = cache.restore_published(self.root, base, None, self.remote, self.root / 'pre-migration-consumer')
            self.assertEqual((stats['compiler_restored'], stats['reports_restored']), (3, 1))
        calls = []
        def produce(root, names, inputs, *, prebuilt):
            calls.extend(names)
            generate(names)
        with patch.object(facets, 'materialize', side_effect=produce):
            result = cache.work(self.root, plan, 0, reports, self.root / 'worker', compiler_remote=self.remote)
        self.assertEqual(calls, ['D5.A'])
        self.assertEqual(result['compiled_modules'], 0)
        self.assertEqual(result['prepared_reports'], 1)
        self.assertEqual(cache.finish(plan, reports)['targets'].keys(), {'D5.A', 'D5.B'})

    def test_report_cli_reads_the_explicit_report_and_paired_compiler_tags(self):
        import lean_module_remote
        compiler_remote, report_remote = MemoryRemote(), MemoryRemote()
        compiler_tag = cache.VERSION_PREFIX + self.source
        report_tag = compiler_tag + '-report'
        compiler = {'version': compiler_tag}
        reports = {'compiler_version': compiler_tag}
        compiler_remote.published = lambda version: compiler if version == compiler_tag else self.fail(version)
        report_remote.published = lambda version: reports if version == report_tag else self.fail(version)
        def remote(root, *, kind='compiler'):
            return report_remote if kind == 'report' else compiler_remote
        args = ['test', '--repository', str(self.root), 'restore', '--kind', 'report', '--version', report_tag,
                '--targets', 'D5.A']
        with patch.object(lean_module_remote, 'Remote', side_effect=remote), patch.object(cache.sys, 'argv', args), \
             patch.object(cache, 'restore_published', return_value={'requested': 1, 'restored': 1}) as restore:
            self.assertEqual(cache.run(), 0)
            restore.assert_called_once_with(self.root.resolve(), compiler, ['D5.A'], compiler_remote,
                                            self.root.resolve() / PROJECT_BUILD, 'report', exact=True, report_remote=report_remote,
                                            report_index=reports)
            restore.return_value = {'requested': 1, 'restored': 0}
            self.assertEqual(cache.run(), 1)
            report_remote.published = lambda version: None
            self.assertEqual(cache.run(), 3)

    def test_report_suffix_requires_published_reports_and_staged_checks_are_explicit(self):
        import lean_module_remote
        compiler_reader, report_reader = MemoryRemote(), MemoryRemote()
        compiler_tag = cache.VERSION_PREFIX + self.source
        report_tag = compiler_tag + '-report'
        index = {'source': self.source, 'version': compiler_tag}
        reports = {'source': self.source, 'compiler_version': compiler_tag}
        report_reader.indexes[report_tag] = reports
        compiler_reader.published = lambda version: index if version == compiler_tag else self.fail(version)
        report_reader.published = lambda version: None
        def reader(root, deadline=None, *, kind='compiler'):
            return report_reader if kind == 'report' else compiler_reader
        args = ['test', '--repository', str(self.root), 'restore', '--version', report_tag, '--targets', 'D5.A']
        with patch.object(lean_module_remote, 'Remote', side_effect=reader), \
             patch.object(cache, 'restore_published', return_value={'requested': 1, 'restored': 1}) as restore:
            with patch.object(cache.sys, 'argv', args):
                self.assertEqual(cache.run(), 3)
            self.assertEqual(cache.fetch_published(self.root, ['D5.A'], None, refresh_stale=False, version=report_tag), 1)
            with patch.object(cache.sys, 'argv', [*args, '--kind', 'report', '--staged']):
                self.assertEqual(cache.run(), 0)
            self.assertEqual(restore.call_args.args[5], 'report')
            self.assertIs(restore.call_args.kwargs['report_index'], reports)
            report_reader.published = lambda version: reports if version == report_tag else self.fail(version)
            with patch.object(cache.sys, 'argv', args):
                self.assertEqual(cache.run(), 0)
            self.assertEqual(cache.fetch_published(self.root, ['D5.A'], None, refresh_stale=False, version=report_tag), 0)
            self.assertEqual(restore.call_args.args[5], 'report')

    def test_incremental_releases_and_scoped_consumers(self):
        plan = self.plan()
        self.assertEqual(set(plan['targets']), {'D5.A', 'D5.B', 'D5.C'})
        self.workers(plan)
        first = cache.finish(plan, self.remote)
        self.assertEqual(self.remote.saves, ['D5'])
        old_archive = self.remote.assets[first['version'], self.version + '-D5.tar.gz']
        for subset in (None, ['D5.A'], ['D5.C']):
            destination = self.root / ('consumer-' + str(subset))
            result = cache.restore(self.root, first, subset, self.remote, destination)
            self.assertEqual(result['restored'], {None: 3, 'D5.A': 1, 'D5.C': 2}[subset[0] if subset else None])
            self.assertFalse((destination / 'lean-inspector/modules').exists())
        cfg = self.cfg.read_text()
        self.cfg.write_text(cfg + '[[lean_exe]]\nname = "auditor"\nroot = "Other.Auditor"\n')
        (self.root / self.modules['Other.Auditor'].source).write_text('def irrelevant := 99\n')
        self.source = 'b' * 40
        self.assertEqual(self.plan(first)['lanes'], [])
        (self.root / self.modules['D5.A'].source).write_text('def valueA := 9\n')
        second_plan = self.plan(first)
        self.assertEqual({n for n, row in second_plan['targets'].items()
                          if row['key'] != first['targets'][n]['key']}, {'D5.A', 'D5.C'})
        shutil.rmtree(self.root / PROJECT_BUILD)
        self.assertEqual(self.workers(second_plan), [{'compiled_modules': 2, 'saved_shards': 1}])
        second = cache.finish(second_plan, self.remote)
        self.assertEqual(first['shards']['D5']['asset'], second['shards']['D5']['asset'])
        self.assertEqual(old_archive, self.remote.assets[first['version'], first['shards']['D5']['asset']])
        self.assertNotEqual(first['shards']['D5']['sha256'], second['shards']['D5']['sha256'])
        self.assertEqual(self.workers(self.plan(second)), [])

    def omega_fixture(self):
        for name in ('OmegaInit', 'OmegaMathlib', 'OmegaChecks'):
            with self.cfg.open('a') as config:
                config.write(f'[[lean_lib]]\nname = "{name}"\nsrcDir = "src"\n')
        for name, code in [('OmegaInit', 'module\n@[expose] public def omegaBase := 1\n'),
                           ('OmegaMathlib', 'import OmegaInit\ndef omegaValue := omegaBase + 1\n'),
                           ('OmegaChecks.Portable.Client', 'import OmegaMathlib\ndef checked := omegaValue\n')]:
            path = Path('src', *name.split('.')).with_suffix('.lean')
            self.modules[name] = Module('trureturing', path, Path('.'))
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(code)
        strict = self.root / 'strict'
        strict.mkdir()
        (strict / 'OmegaInit.lean').write_text('module\n@[expose] public def omegaBase := 7\n')
        (strict / 'OmegaMathlib.lean').write_text('import OmegaInit\ndef omegaValue := omegaBase + 1\n')
        (self.root / 'D5/A.lean').write_text('import OmegaMathlib\ndef valueA := omegaValue\n')
        checks = self.root / 'src/OmegaChecks'
        for helper in ('strict_lake.py', 'portable.py', 'Portable/Exports.lean'):
            (checks / helper).write_text('')
        (checks / 'Portable/ArtifactHashes.lean').write_text('''import Lake.Build.Trace

def main : IO Unit := do
  for path in (← (← IO.getStdin).readToEnd).splitOn "\\n" do
    IO.println (← Lake.computeBinFileHash path).hex
''')
        common = self.root / '.lake/omega-common-src'

        def layout(strict_backend, with_reg, common_dir=None):
            self.assertFalse(with_reg)
            if not strict_backend and common_dir is None:
                return ['lake'], {'': self.root / PROJECT_BUILD / 'lib/lean'}
            label = 'omega-common' if common_dir else 'omega-strict'
            source = common_dir or 'strict'
            text = self.cfg.read_text()
            for name in ('OmegaInit', 'OmegaMathlib'):
                text = text.replace(f'name = "{name}"\nsrcDir = "src"', f'name = "{name}"\nsrcDir = "{source}"')
            build = PROJECT_BUILD / label
            config = self.root / '.lake' / (label + '.toml')
            config.write_text(f'buildDir = "{build}"\n' + text)
            return ['lake', '-f', str(config)], {'': self.root / build / 'lib/lean'}

        def derived_facades(*args):
            names = args[2]
            normal = {n: (self.root / self.modules[n].source).read_bytes() for n in names}
            generated = dict(normal, OmegaInit=b'module\n@[expose] public def omegaBase := 11\n')
            return normal, generated

        strict_api = SimpleNamespace(ROOT=self.root.resolve(), COMMON_SRC=common, lake_layout=layout)
        portable_api = SimpleNamespace(ROOT=self.root.resolve(), derived_facades=derived_facades,
                                       output=lambda *args: self.lake(*args[1:]).stdout)
        self.enterContext(patch.object(cache.importlib, 'import_module', side_effect=lambda name: {
            'strict_lake': strict_api, 'portable': portable_api}[name]))
        return portable_api

    def test_strict_foundation_restores_the_ordinary_native_plugin(self):
        from lean_artifact_inventory import plugin_outputs

        self.omega_fixture()
        plugin = cache.inventory.INIT_PLUGIN
        helpers = {plugin + '.Layout', plugin + '.Proofs'}
        names = helpers | {plugin}
        for name in sorted(names):
            source = Path('src', *name.split('.')).with_suffix('.lean')
            self.modules[name] = Module('trureturing', source, Path('.'))
            path = self.root / source
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(('import ' + '\nimport '.join(sorted(helpers)) + '\n') if name == plugin
                            else 'namespace ' + name + '\ndef value : Nat := 1\nend ' + name + '\n')
        with self.cfg.open('a') as file:
            file.write(f'\n[[lean_lib]]\nname = "{plugin}"\nsrcDir="src"\n')
        modules, original = cache.checkout_targets(self.root)
        self.assertIn(plugin, original['OmegaInit']['deps'])
        self.assertEqual(set(original[plugin]['deps']), helpers)
        for n in names:
            self.assertEqual(modules[n].extra_builds, ())
            self.assertTrue(modules[n].plugin_input)
        with patch.object(cache, 'binary_platform', return_value=('linux', 'other-architecture')):
            _, other_host = cache.checkout_targets(self.root)
        self.assertNotEqual(original[plugin + '.Layout']['key'], other_host[plugin + '.Layout']['key'])
        self.assertNotEqual(original['OmegaInit']['key'], other_host['OmegaInit']['key'])
        self.assertEqual(original['D5.B']['key'], other_host['D5.B']['key'])
        archive = self.root / 'plugin.tar.gz'
        cache.compile_omega_outputs(self.root, modules, names, False)
        descriptor = pack_shard(self.root, modules, names, archive, 'c'*64, kind='compiler')
        with tempfile.TemporaryDirectory() as tmp:
            other = Path(tmp) / 'checkout'
            shutil.copytree(self.root, other, ignore=shutil.ignore_patterns('.lake', '*.tar.gz'))
            dest = other / PROJECT_BUILD
            self.assertEqual(restore_shard(archive, descriptor, names, modules, dest,
                                           root=other, kind='compiler'), names)
            cache.materialize_shared(dest, modules, names)
            config = other / 'strict-plugin.toml'
            text = (other / 'lakefile.toml').read_text().replace('name = "OmegaInit"\n',
                f'name = "OmegaInit"\nneeds=["{plugin}:shared"]\nplugins=["{plugin}:shared"]\n')
            config.write_text('buildDir=".lake/build/omega-strict"\n' + text)
            subprocess.run(['lake', '-f', config, '--no-build', 'build', plugin + ':shared'], cwd=other, check=True)
            built = subprocess.run(['lake', '-f', config, 'build', '+OmegaInit:olean'], cwd=other,
                                   check=True, capture_output=True, text=True)
            self.assertNotIn('Built ' + plugin, built.stdout + built.stderr)
        # A different-platform library in the same archive does not exclude a portable sibling.
        self.compile(self.root, modules, ['D5.B'])
        mixed = self.root / 'mixed-native.tar.gz'
        mixed_row = pack_shard(self.root, modules, names | {'D5.B'}, mixed, 'd'*64, kind='compiler')
        other_platform = 'darwin' if cache.sys.platform != 'darwin' else 'linux'
        with patch.object(cache.sys, 'platform', other_platform):
            self.assertEqual(restore_shard(mixed, mixed_row, ['D5.B'], modules, self.root / 'portable',
                                           root=self.root, kind='compiler'), {'D5.B'})
        path, = [p for p in plugin_outputs(plugin, modules[plugin]) if p.parent.name == 'lib']
        (self.root / PROJECT_BUILD / path).write_bytes(b'invalid native plugin')
        with self.assertRaisesRegex(ValueError, 'differs from its Lake trace'):
            pack_shard(self.root, modules, names, archive, 'c'*64, kind='compiler')
        helper = modules[plugin + '.Layout'].source
        with (self.root / helper).open('a') as source:
            source.write('def extraPluginLayout := 2\n')
        _, updated = cache.checkout_targets(self.root)
        for name in (plugin + '.Layout', plugin, 'OmegaInit', 'OmegaMathlib', 'D5.A'):
            self.assertNotEqual(original[name]['key'], updated[name]['key'], name)
        self.assertEqual(original['D5.B']['key'], updated['D5.B']['key'])

    def test_omega_backends_share_module_identity_and_restore_together(self):
        self.omega_fixture()
        strict = self.root / 'strict'
        checks = self.root / 'src/OmegaChecks'
        plan = self.plan()
        modules, _ = cache.checkout_targets(self.root)
        self.assertEqual(modules['OmegaMathlib'].extra_builds, (Path('omega-strict'), Path('omega-common')))
        self.assertEqual(modules['D5.A'].extra_builds, (Path('omega-strict'),))
        self.assertEqual(modules['D5.B'].extra_builds, ())
        self.assertTrue({'OmegaInit', 'OmegaMathlib', 'OmegaChecks.Portable.Client'} <= plan['targets'].keys())
        self.workers(plan)
        index = cache.finish(plan, self.remote)
        self.assertFalse(self.plan(index)['lanes'])
        build = self.root / PROJECT_BUILD
        paths = ['lib/lean/OmegaInit.olean', 'omega-strict/lib/lean/OmegaInit.olean',
                 'omega-common/lib/lean/OmegaInit.olean']
        outputs = {path: (build / path).read_bytes() for path in paths}
        self.assertEqual(len(set(outputs.values())), 3)
        shutil.rmtree(build)
        result = cache.restore(self.root, index, ['D5.C', 'OmegaChecks.Portable.Client'], self.remote, build)
        self.assertEqual(result['restored'], 5)
        self.assertEqual({path: (build / path).read_bytes() for path in paths}, outputs)
        self.assertFalse((build / 'lib/lean/D5/B.olean').exists())
        for backend in (None, 'omega-strict', 'omega-common'):
            options = ['-f', str(self.root / '.lake' / (backend + '.toml'))] if backend else []
            self.lake(*options, '--no-build', 'build', '+OmegaChecks.Portable.Client:olean')

        name = 'OmegaInit'
        row = index['shards'][index['targets'][name]['shard']]
        archive = self.root / 'omega.tar.gz'
        self.remote.download(row, archive)

        # An independent official build has the same outputs but local paths in its trace.
        warm = self.root / 'warm'
        (warm / 'src').mkdir(parents=True)
        for source in ('lean-toolchain', 'lakefile.toml', 'src/OmegaInit.lean'):
            shutil.copyfile(self.root / source, warm / source)
        subprocess.run(['lake', 'build', '+OmegaInit:olean'], cwd=warm, check=True, capture_output=True)
        warm_build = warm / PROJECT_BUILD
        official_trace = Path(paths[0]).with_suffix('.trace')
        local_trace = (warm_build / official_trace).read_bytes()
        self.assertNotEqual(local_trace, (build / official_trace).read_bytes())
        for missing_backends in (('omega-strict', 'omega-common'), ('omega-strict',), ('omega-common',)):
            with self.subTest(missing_backends=missing_backends):
                for backend in missing_backends:
                    if (warm_build / backend).exists():
                        shutil.rmtree(warm_build / backend)
                result = cache.restore(self.root, index, [name], self.remote, warm_build)
                self.assertEqual(result['restored'], 1)
                self.assertEqual((warm_build / official_trace).read_bytes(), local_trace)
                self.assertEqual({path: (warm_build / path).read_bytes() for path in paths}, outputs)

        # Wrong bytes with the original trace and sidecar cannot be published or restored.
        for crossed_path in paths:
            with self.subTest(crossed_path=crossed_path):
                path = build / crossed_path
                wrong_bytes = outputs[paths[1] if crossed_path == paths[0] else paths[0]]
                path.write_bytes(wrong_bytes)
                try:
                    rejected = self.root / 'unpublishable.tar.gz'
                    with self.assertRaisesRegex(ValueError, 'artifact differs from its Lake trace'):
                        pack_shard(self.root, modules, [name], rejected, 'a' * 64)
                    self.assertFalse(rejected.exists())
                finally:
                    path.write_bytes(outputs[crossed_path])

                # Give the altered archive a valid transport checksum so restoration reaches Lake verification.
                crossed_archive = self.root / 'crossed.tar.gz'
                with tarfile.open(archive) as original, tarfile.open(crossed_archive, 'w:gz') as tampered:
                    for entry in original:
                        data = original.extractfile(entry).read()
                        if entry.name == crossed_path:
                            data = wrong_bytes
                        entry.size = len(data)
                        tampered.addfile(entry, io.BytesIO(data))
                payload = crossed_archive.read_bytes()
                crossed_row = dict(row, sha256=hashlib.sha256(payload).hexdigest(), bytes=len(payload))
                fresh = self.root / 'unrestorable'
                with self.assertRaisesRegex(ValueError, 'artifact differs from its Lake trace'):
                    restore_shard(crossed_archive, crossed_row, [name], modules, fresh, root=self.root, kind='compiler')
                self.assertFalse(fresh.exists())

        # A module with a different backend inventory cannot consume this member.
        crossed = {name: replace(modules[name], extra_builds=tuple(reversed(modules[name].extra_builds)))}
        with self.assertRaisesRegex(ValueError, 'build path differs'):
            restore_shard(archive, row, [name], crossed, self.root / 'crossed', root=self.root, kind='compiler')
        conflict = self.root / 'conflict'
        conflicting = conflict / paths[1]
        conflicting.parent.mkdir(parents=True)
        conflicting.write_bytes(b'local strict artifact')
        self.assertEqual(restore_shard(archive, row, [name], modules, conflict, root=self.root, kind='compiler'), set())
        self.assertEqual(conflicting.read_bytes(), b'local strict artifact')
        self.assertFalse((conflict / paths[0]).exists())
        self.assertFalse((conflict / paths[2]).exists())
        official_only = {name: replace(modules[name], extra_builds=())}
        with self.assertRaisesRegex(ValueError, 'build path differs'):
            restore_shard(archive, row, [name], official_only, self.root / 'legacy', kind='compiler')
        legacy = self.root / 'legacy.tar.gz'
        legacy_row = pack_shard(self.root, official_only, [name], legacy, 'a' * 64)
        with self.assertRaisesRegex(ValueError, 'build path differs'):
            restore_shard(legacy, legacy_row, [name], modules, self.root / 'missing-backends')
        (build / paths[1]).unlink()
        with self.assertRaisesRegex(ValueError, 'incomplete compiler artifacts'):
            pack_shard(self.root, modules, [name], self.root / 'incomplete.tar.gz', 'a' * 64)

        def changed():
            _, current = cache.checkout_targets(self.root)
            return {n for n in current if current[n]['key'] != index['targets'][n]['key']}

        # A direct OmegaMathlib consumer changes even without importing OmegaMath.
        (strict / 'OmegaMathlib.lean').write_text('import OmegaInit\ndef omegaValue := omegaBase + 2\n')
        self.assertTrue({'OmegaMathlib', 'D5.A', 'D5.C', 'OmegaChecks.Portable.Client'} <= changed())
        self.assertNotIn('D5.B', changed())
        stale = cache.restore(self.root, index, ['D5.C'], self.remote, self.root / 'stale')
        self.assertEqual(stale['restored'], 0)
        (strict / 'OmegaMathlib.lean').write_text('import OmegaInit\ndef omegaValue := omegaBase + 1\n')
        self.assertFalse(changed())
        (checks / 'Portable/Exports.lean').write_text('-- changed common generator\n')
        self.assertTrue({'OmegaInit', 'OmegaMathlib', 'OmegaChecks.Portable.Client', 'D5.A', 'D5.C'} <= changed())
        self.assertNotIn('D5.B', changed())
        (checks / 'strict_lake.py').write_text('# changed strict configuration\n')
        self.assertTrue({'OmegaInit', 'OmegaMathlib', 'D5.A', 'D5.C'} <= changed())

    def test_strict_uses_the_omegainit_family_and_shares_ordinary_prerequisites(self):
        self.omega_fixture()
        leaf = 'OmegaInit.Leaf'
        path = Path('src/OmegaInit/Leaf.lean')
        for directory, value in [('src', 3), ('strict', 4)]:
            source = self.root / directory / 'OmegaInit/Leaf.lean'
            source.parent.mkdir(exist_ok=True)
            source.write_text(f'def leafValue := {value}\n')
        self.modules[leaf] = Module('trureturing', path, Path('.'))
        (self.root / 'D5/A.lean').write_text('import OmegaInit.Leaf\nimport D5.B\ndef valueA := leafValue+valueB\n')
        plan = self.dag_plan(workers=2)
        dag = plan['compiler_dag']
        from lean_module_dag import worker_modules
        modules = worker_modules(self.root, dag)
        self.assertEqual(modules['D5.A'].extra_builds, (Path('omega-strict'),))
        self.assertEqual(modules['D5.C'].extra_builds, (Path('omega-strict'),))
        ordinary = modules['D5.B']
        self.assertEqual(ordinary.extra_builds, ())
        self.assertEqual(ordinary.shared_builds, (Path('omega-strict'),))
        self.workers(plan)
        index = cache.finish(plan, self.remote)
        build = self.root / PROJECT_BUILD
        shutil.rmtree(build)
        cache.restore(self.root, index, ['D5.C'], self.remote, build, kind='compiler')
        official = build / 'lib/lean/D5/B.trace'
        shared = build / 'omega-strict/lib/lean/D5/B.trace'
        self.assertEqual(official.read_bytes(), shared.read_bytes())
        config = self.root / '.lake/omega-strict.toml'
        self.lake('-f', str(config), '--no-build', 'build', '+D5.C:olean')
        self.assertFalse((build / 'omega-common/lib/lean/D5/B.olean').exists())

    def test_compiled_backend_selection_survives_scoped_cache_and_marker_removal(self):
        api = self.omega_fixture()
        with self.cfg.open('a') as config:
            config.write('[[lean_lib]]\nname = "OmegaBuild"\nsrcDir = "src"\n')
        name = 'OmegaBuild.Commands'
        source = Path('src/OmegaBuild/Commands.lean')
        self.modules[name] = Module('trureturing', source, Path('.'))
        (self.root / source).parent.mkdir(parents=True)
        (self.root / source).write_text('def commandProvider := true\n')
        for reader_name, code in [('OmegaBuild.Plan', 'import OmegaBuild.Parts'),
                                  ('OmegaBuild.Parts', 'def planSetting := 1')]:
            source = Path('src', *reader_name.split('.')).with_suffix('.lean')
            self.modules[reader_name] = Module('trureturing', source, Path('.'))
            (self.root / source).write_text(code + '\n')
        marked = self.root / 'D5/A.lean'
        marked.write_text('import OmegaBuild.Commands\nimport OmegaMathlib\ndef valueA := omegaValue\n')
        (self.root / 'D5/B.lean').write_text('import OmegaBuild.Commands\ndef valueB := commandProvider\n')
        (self.root / 'src/OmegaChecks/Portable/Client.lean').write_text('import D5.A\ndef portable := valueA\n')
        reasons = {'D5.A': ['D5.A'], 'D5.C': ['D5.C', 'D5.A'],
                   'OmegaChecks.Portable.Client': ['OmegaChecks.Portable.Client', 'D5.A']}
        read = set()

        def backend_plan(search_path, names):
            for module in names:
                artifact = Path(*module.split('.')).with_suffix('.olean')
                self.assertTrue(any((Path(d) / artifact).is_file() for d in search_path.split(os.pathsep)))
            read.update(names)
            return {'mathlibOnly': {n: reasons[n] for n in names if n in reasons}}

        api.backend_plan = backend_plan
        plan = self.plan()
        self.assertFalse(read)
        self.workers(plan)
        index = cache.finish(plan, self.remote)
        self.assertEqual(read, set(reasons))
        build = self.root / PROJECT_BUILD
        shutil.rmtree(build)
        read.clear()
        result = cache.restore(self.root, index, ['D5.C', 'D5.B', 'OmegaChecks.Portable.Client'],
                               self.remote, build)
        self.assertGreater(result['restored'], 0)
        self.assertFalse(read)
        for n in reasons:
            base = Path('lib/lean', *n.split('.')).with_suffix('.olean')
            self.assertTrue((build / base).is_file())
            self.assertFalse((build / 'omega-strict' / base).exists())
            self.assertFalse((build / 'omega-common' / base).exists())
        self.assertFalse((build / 'omega-strict/lib/lean/D5/B.olean').exists())
        for filename in ('src/OmegaBuild/Plan.lean', 'src/OmegaBuild/Parts.lean', 'src/OmegaChecks/portable.py'):
            reader_file = self.root / filename
            original = reader_file.read_bytes()
            reader_file.write_bytes(original + b'\n')
            changed = self.plan(index)
            self.assertEqual(changed['targets']['D5.B']['key'], plan['targets']['D5.B']['key'])
            for name in reasons:
                self.assertNotEqual(changed['targets'][name]['key'], plan['targets'][name]['key'])
            stale = self.root / ('stale-' + reader_file.name)
            cache.restore(self.root, index, ['D5.C'], self.remote, stale)
            self.assertFalse((stale / 'lib/lean/D5/C.olean').exists())
            reader_file.write_bytes(original)
        self.source = 'b' * 40
        marked.write_text(marked.read_text().replace('def valueA', '-- removed marker\ndef valueA'))
        reasons.clear()
        next_plan = self.plan(index)
        self.assertNotEqual(plan['targets']['D5.C']['key'], next_plan['targets']['D5.C']['key'])
        self.workers(next_plan)
        for n in ('D5.A', 'D5.C', 'OmegaChecks.Portable.Client'):
            self.assertTrue((build / 'omega-strict/lib/lean' / Path(*n.split('.')).with_suffix('.olean')).exists())
        self.assertTrue((build / 'omega-common/lib/lean/OmegaChecks/Portable/Client.olean').exists())

    def test_new_names_use_the_mathlib_release_and_inherit_original_addresses(self):
        manifest = self.root / 'lake-manifest.json'
        manifest.write_text(json.dumps({'packages': [
            {'name': 'mathlib', 'rev': self.pin, 'inputRev': self.version}]}))
        self.assertEqual(cache.publication_mathlib(self.root), (self.pin, 'v4.35.0'))
        manifest.write_text(json.dumps({'packages': [{'name': 'mathlib', 'rev': self.pin, 'inputRev': self.pin}]}))
        with self.assertRaisesRegex(ValueError, 'mathlib release version'):
            cache.publication_mathlib(self.root)

        _, targets = cache.checkout_targets(self.root)
        criteria = cache.shard_row(self.pin, self.version, targets, 'D5', list(targets))
        self.assertEqual(criteria['asset'], 'v4.35.0-D5.tar.gz')
        self.assertEqual(criteria['key'], criteria['asset'])
        historical = dict(criteria, key=self.pin + '-D5', asset=self.pin + '-D5.tar.gz',
                          version='lean-modules-' + self.source, bytes=123, sha256='c'*64)
        base = {'source': self.source, 'version': historical['version'], 'targets': targets,
                'shards': {'D5': historical}}
        plan = cache.make_plan('b'*40, self.pin, targets, base, self.remote, cache.DEFAULT_CAPACITY, 2,
                               mathlib_version=self.version)
        self.assertEqual(plan['lanes'], [])
        self.assertEqual(cache.finish(plan, self.remote)['shards']['D5'], historical)
        self.assertEqual(self.remote.saves, [])

    def test_first_plan_uses_verified_compressed_sizes_for_layout(self):
        _, targets = cache.checkout_targets(self.root)
        legacy = {'targets': {n: {'bytes': 12} for n in targets}}
        guessed = self.plan(capacity=40)
        self.assertEqual(len(guessed['shards']), 3)
        measured = cache.make_plan(self.source, self.pin, targets, None, self.remote, 40, 2, mathlib_version=self.version, legacy=legacy)
        self.assertEqual(measured['shards'].keys(), {'D5'})
        self.assertEqual(measured['legacy'], legacy)

    def test_actual_oversize_split_survives_interruption_and_upgrade(self):
        # Start with a cold underestimate so real compressed bytes trigger the split in the worker.
        with patch.object(cache, 'DEFAULT_MODULE_BYTES', 1):
            initial = self.plan(capacity=200)
            self.assertEqual(list(initial['shards']), ['D5'])
            self.remote.fail = 'D5.B'
            with self.assertRaises(InterruptedError):
                self.workers(initial)
            self.assertEqual(self.remote.saves, ['D5.A'])
            self.assertEqual(self.remote.indexes, {})
            self.remote.fail = None
            shutil.rmtree(self.root / PROJECT_BUILD)
            retry = self.plan(capacity=200)
            self.assertEqual(set(retry['inherited']), {'D5.A'})
            self.workers(retry)
            first = cache.finish(retry, self.remote)
            self.assertCountEqual(self.remote.saves, ['D5.A', 'D5.B', 'D5.C'])
            self.assertEqual(self.plan(first, capacity=200)['lanes'], [])
            self.pin = '2' * 40
            self.source = 'c' * 40
            upgraded = self.plan(first, capacity=200)
            self.assertFalse(upgraded['inherited'])
            self.assertTrue(all(row['key'].startswith(self.version + '-') for row in upgraded['shards'].values()))


if __name__ == '__main__':
    unittest.main()
