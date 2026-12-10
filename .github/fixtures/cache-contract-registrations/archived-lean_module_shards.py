"""Plan stable namespace shards and transport their modules' compiler and report outputs."""

from collections import defaultdict
from contextlib import contextmanager
from dataclasses import replace
import gzip
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile

from lean_artifact_inventory import Module, PROJECT_BUILD, compiler_path, compiler_variants, lean_artifact_paths, plugin_outputs, plugin_paths
from lean_cache_release import has_unsafe_parent, install_scoped, report_selection
from lean_cache_release_io import archive_sha, copy_chunks
from lean_compile_layers import check_outputs
from lean_release_index import safe_path, valid_digest

DEFAULT_CAPACITY = 256 * 1024**2
MANIFEST = 'shard-members.json'
NAME = re.compile(r'[A-Za-z0-9_-]+(?:\.[A-Za-z0-9_-]+)*')
ARTIFACT_HASH_READER = Path(__file__).with_name('ModuleArtifactHashes.lean').resolve()


def prefixes(name):
    while name:
        yield name
        name = name.rpartition('.')[0]


def plan_shards(sizes, capacity=DEFAULT_CAPACITY, previous=None):
    """Preserve prior namespace boundaries, splitting an overflowing group by its heaviest branches."""
    if type(capacity) is not int or capacity <= 0:
        raise ValueError('invalid shard capacity')
    previous = previous or {}
    groups = defaultdict(list)
    for name, size in sizes.items():
        if not NAME.fullmatch(name) or type(size) is not int or size < 0:
            raise ValueError('invalid module name or size: ' + str(name))
        owner = next((p for p in prefixes(name) if p in previous), name.partition('.')[0])
        groups[owner].append(name)

    result = {}

    def assign(prefix, names):
        size = sum(sizes[n] for n in names)
        if len(names) == 1 or size <= capacity:
            key = names[0] if len(names) == 1 and size > capacity else prefix
            result[key] = sorted(names)
            return
        branches = defaultdict(list)
        retained = []
        for name in names:
            if name == prefix:
                retained.append(name)
            else:
                component = name.removeprefix(prefix + '.').partition('.')[0]
                child = prefix + '.' + component
                branches[child].append(name)
        ranked = sorted((-sum(sizes[n] for n in branch), child) for child, branch in branches.items())
        for negative_size, child in ranked:
            if size > capacity:
                assign(child, branches[child])
                size += negative_size
            else:
                retained.extend(branches[child])
        if retained:
            result[prefix] = sorted(retained)

    for prefix, names in groups.items():
        assign(prefix, names)
    return dict(sorted(result.items()))


def lookup_shard(name, module_to_shard, shards):
    """Resolve the most specific registered membership, or a registered cross-namespace owner."""
    owner = module_to_shard[name]
    for prefix in prefixes(name):
        if prefix in shards and name in shards[prefix]:
            if prefix != owner:
                raise ValueError('shard membership disagrees with the module index: ' + name)
            return prefix
    if name not in shards.get(owner, ()):
        raise ValueError('missing module in registered shard: ' + name)
    return owner


def report_paths(name):
    directory = Path('lean-inspector/modules')
    return tuple(directory / (name + suffix) for suffix in ('.zip', '.zip.hash', '.zip.trace'))


def report_fact_path(name):
    if not NAME.fullmatch(name):
        raise ValueError('invalid Report facts module: ' + name)
    return Path('lean-inspector/report-facts') / (name + '.json.gz')


def read_trace(path):
    return json.loads(path.read_bytes(), object_pairs_hook=report_selection.unique_object)


def inspector_publication(module="publication"):
    # Compiler-only consumers can run from a reduced transport-tools installation.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'lean-inspector'))
    try:
        return __import__(module)
    finally:
        sys.path.pop(0)


def check_report_utility(root, name, row, module, public):
    utility = module.report_utility
    evidence = row.get('utility_refutation')
    if utility is None:
        if evidence is not None:
            raise ValueError('unexpected report utility evidence: ' + name)
        return
    fields = {'claimGid': 'claim_gid', 'claimSourcePath': 'claim_source_path',
              'claimSourceSha256': 'claim_source_sha256', 'resultGid': 'result_gid'}
    if (utility['resultModule'] != name or utility['modulePath'] != module.source.as_posix() or evidence is None
            or any(utility[key] != evidence[field] for key, field in fields.items())):
        raise ValueError('report utility differs from its current obligation: ' + name)
    path = safe_path(utility['claimSourcePath'])
    claim = root / path
    if (has_unsafe_parent(root, path) or claim.is_symlink() or not claim.is_file()
            or 'sha256:' + public.digest(claim) != utility['claimSourceSha256']):
        raise ValueError('stale or unsafe report utility claim source: ' + name)


def verify_report(root, build, name, module, hashes):
    archive, sidecar, trace = report_paths(name)
    public = inspector_publication()
    document = read_trace(build / trace)
    output = document.get('outputs') if isinstance(document, dict) else None
    if (not isinstance(output, str) or not re.fullmatch(r'[0-9a-f]{16}\.zip', output)
            or not isinstance(document.get('depHash'), str) or not re.fullmatch(r'[0-9a-f]{16}', document['depHash'])
            or (build / sidecar).read_bytes() != output[:16].encode('ascii')):
        raise ValueError('invalid Lake report trace or hash for ' + name)

    source = root / module.source
    if source.is_symlink() or has_unsafe_parent(root, module.source) or not source.is_file():
        raise ValueError('unsafe report source: ' + str(source))
    try:
        with tempfile.TemporaryDirectory() as directory:
            report = public.unpack(build / archive, directory, ('', '.materials.zip', '.provenance.json'))
            rows = public.validate_rows(report, public.member(report, '.materials.zip'))
            if (len(rows) != 1 or rows[0]['module'] != name or rows[0]['source_path'] != module.source.as_posix()
                    or rows[0]['source_sha256'] != 'sha256:' + public.digest(source)):
                raise ValueError('report differs from the current module or source: ' + name)
            check_report_utility(root, name, rows[0], module, public)
            public.validate_origin(report, rows)
    except zipfile.BadZipFile as error:
        raise ValueError('invalid report ZIP for ' + name) from error
    hashes[build / archive] = output[:16]
    return build / trace


def read_artifact_hashes(root, request):
    observed = subprocess.run(['lean', '--run', str(ARTIFACT_HASH_READER)], cwd=root, text=True,
                              input=json.dumps(request), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if observed.returncode:
        raise ValueError('Lake artifact or report trace verification failed: ' + observed.stderr + observed.stdout)
    return observed.stdout.splitlines()


@contextmanager
def artifact_hash_reader(root):
    """Share one verifier across the independently authenticated archives in a restore."""
    with subprocess.Popen(['lean', '--run', str(ARTIFACT_HASH_READER), '--stream'], cwd=root,
                          text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        def read(request):
            process.stdin.write(json.dumps(request) + '\n')
            process.stdin.flush()
            line = process.stdout.readline()
            if not line:
                raise ValueError('artifact hash reader exited before answering')
            result = json.loads(line)
            if not isinstance(result, list):
                raise ValueError(f'Lake artifact or report trace verification failed: {result}')
            return result

        try:
            yield read
        finally:
            process.stdin.close()


def verify_backend_hashes(root, build, modules, grouped, *, destination=None, reports_only=False, all_compilers=False,
                          lake_seeds=(), hash_reader=None):
    """Verify reports and selected compiler outputs against their Lake traces."""
    hashes = {}
    local_traces = []
    traces = []
    for name, module in modules.items():
        if module.report:
            if not set(report_paths(name)) <= grouped[name]:
                raise ValueError('missing module report, hash or trace: ' + name)
            traces.append(str(verify_report(root, build, name, module, hashes).absolute()))
            trace = report_paths(name)[2]
            if destination is not None and not has_unsafe_parent(destination, trace):
                live = destination / trace
                if not live.is_symlink() and live.is_file():
                    local_traces.append(live)
        if module.plugin_input and not reports_only:
            if not plugin_paths(name, module) <= grouped[name]:
                raise ValueError('missing native compiler plugin output: ' + name)
            for output in plugin_outputs(name, module):
                trace = output.with_name(output.name + '.trace')
                sidecar = output.with_name(output.name + '.hash')
                suffix = 'o' if output.name.endswith('.c.o.export') else output.suffix[1:]
                description = read_trace(build / trace)['outputs']
                if (not isinstance(description, str)
                        or not re.fullmatch(r'[0-9a-f]{16}\.' + suffix, description)
                        or (build / sidecar).read_text() != description[:16]):
                    raise ValueError('native compiler output differs from its Lake trace: ' + str(output))
                hashes[build / output] = description[:16]
                traces.append(str((build / trace).absolute()))
        verify_compiler = all_compilers or name in lake_seeds
        if reports_only or not (verify_compiler or module.extra_builds or module.conditional_backends):
            continue
        for variant in compiler_variants(module):
            trace = compiler_path(name, variant, 'lib/lean', 'trace')
            if verify_compiler:
                traces.append(str((build / trace).absolute()))
            outputs = read_trace(build / trace)['outputs']
            descriptors = dict(zip(('olean', 'olean.server', 'olean.private'), outputs['o']))
            descriptors.update(ilean=outputs['i'], c=outputs['c'])
            for key, suffix in (('rs', 'ir.sig'), ('r', 'ir'), ('b', 'bc')):
                if key in outputs:
                    descriptors[suffix] = outputs[key]

            traced = {trace}
            for suffix, description in descriptors.items():
                location = 'ir' if suffix in ('c', 'bc') else 'lib/lean'
                path = compiler_path(name, variant, location, suffix)
                sidecar = path.with_name(path.name + '.hash')
                if (not isinstance(description, str)
                        or not re.fullmatch(r'[0-9a-f]{16}\.' + re.escape(suffix), description)
                        or not {path, sidecar} <= grouped[name]):
                    raise ValueError(f'invalid Lake output description for {path}')
                digest = description[:16]
                if (build / sidecar).read_bytes() != digest.encode('ascii'):
                    raise ValueError(f'artifact sidecar differs from its Lake trace: {sidecar}')
                traced.update((path, sidecar))
                hashes[build / path] = digest
            if (grouped[name] & lean_artifact_paths(name, variant)) != traced:
                raise ValueError(f'untraced compiler artifacts: {name} in {variant.build}')

    if hashes:
        request = dict(files=[str(path.absolute()) for path in hashes], traces=traces,
                       localTraces=[str(path.absolute()) for path in local_traces])
        readings = hash_reader(request) if hash_reader is not None else read_artifact_hashes(root, request)
        for (path, digest), actual in zip(hashes.items(), readings[:len(hashes)], strict=True):
            if actual != digest:
                raise ValueError(f'artifact differs from its Lake trace: {path}')
        return {path for path, status in zip(local_traces, readings[len(hashes):], strict=True) if status != 'valid'}
    return set()


def file_identity(info):
    return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def traces_match(live, staged):
    # Lake records checkout-specific paths in the diagnostic inputs and log.
    try:
        current = read_trace(live)
    except ValueError:
        return False
    published = read_trace(staged)
    return (isinstance(current, dict) and isinstance(published.get('depHash'), str)
            and all(current.get(key) == published.get(key) for key in ('schemaVersion', 'depHash', 'outputs')))


def checked_shard_files(root, selected, kind, verify_compilers):
    build = root / PROJECT_BUILD
    if build.is_symlink() or build.parent.is_symlink():
        raise ValueError('unsafe build directory')
    grouped = {}
    verified_files = {}
    for name, module in selected.items():
        paths = set()
        candidates = set() if kind == 'report' else lean_artifact_paths(name, module)
        reports = set(report_paths(name)) if module.report else set()
        for path in candidates | reports:
            file = build / path
            if file.is_symlink() or has_unsafe_parent(build, path):
                raise ValueError('unsafe compiler artifact: ' + str(path))
            if file.is_file():
                paths.add(path)
                if verify_compilers or module.extra_builds or module.conditional_backends or module.plugin_input or path in reports:
                    verified_files[path.as_posix()] = file_identity(file.stat())
        grouped[name] = paths
    if kind != 'report':
        check_outputs(build, selected, grouped)
    verify_backend_hashes(root, build, selected, grouped, reports_only=kind == 'report',
                          all_compilers=verify_compilers)
    return grouped, verified_files


def pack_shard(root, modules, members, output, fingerprint, *, kind='combined', verify_compilers=False,
               assembly=None, report_facts=()):
    if kind not in ('combined', 'compiler', 'report'):
        raise ValueError('unknown module shard kind: ' + str(kind))
    if not valid_digest(fingerprint):
        raise ValueError('invalid module shard fingerprint')
    build = root / PROJECT_BUILD
    selected = {name: modules[name] for name in members}
    if not selected:
        raise ValueError('empty module shard')
    if kind == 'compiler':
        selected = {name: replace(module, report=False) for name, module in selected.items()}
    if kind == 'report' and not all(module.report for module in selected.values()):
        raise ValueError('report-only archive includes a module without a report')
    facts = set(report_facts)
    if facts and (kind != 'report' or not facts <= selected.keys()):
        raise ValueError('Report facts must belong to this Report unit')
    grouped, verified_files = checked_shard_files(root, selected, kind, verify_compilers)
    for name in sorted(facts):
        relative = report_fact_path(name)
        path = build / relative
        if path.is_symlink() or has_unsafe_parent(build, relative) or not path.is_file():
            raise ValueError('missing or unsafe Report facts for ' + name)
        grouped[name].add(relative)
        verified_files[relative.as_posix()] = file_identity(path.stat())
    index = {n: {'build': selected[n].build.as_posix(), 'paths': sorted(map(str, grouped[n]))}
             for n in sorted(selected)}
    projection_cache = inspector_publication('projection_cache') if kind == 'report' else None
    for name, row in index.items():
        if name in facts:
            row['report_facts'] = True
        if projection_cache:
            proof = projection_cache.publication_evidence(build, name, build / report_paths(name)[0])
            if proof is not None:
                row['classification'] = proof
        if kind != 'report' and selected[name].plugin_input:
            row['plugin_input'] = True
        if selected[name].report:
            row['report'] = True
        if kind != 'report' and selected[name].extra_builds:
            row['extra_builds'] = [p.as_posix() for p in selected[name].extra_builds]
    if assembly is not None:
        index[min(index)]['compiler_assembly'] = assembly
    manifest = json.dumps(index, separators=(',', ':')).encode()
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as directory:
        candidate = Path(directory) / 'shard.tar.gz'
        module_sizes = {}
        with candidate.open('wb') as raw, gzip.GzipFile(
            filename=fingerprint, fileobj=raw, mode='wb', compresslevel=1, mtime=0,
        ) as compressed, tarfile.open(fileobj=compressed, mode='w') as archive:
            entry = tarfile.TarInfo(MANIFEST)
            entry.size = len(manifest)
            archive.addfile(entry, io.BytesIO(manifest))
            compressed.flush()
            for name, row in index.items():
                start = raw.tell()
                for path in row['paths']:
                    with (build / path).open('rb') as source:
                        # Confirm that verified content has stayed stable through hashing and packing.
                        info = os.fstat(source.fileno())
                        verified = verified_files.get(path)
                        if verified is not None and file_identity(info) != verified:
                            raise ValueError(f'compiler artifact changed during packing: {path}')
                        entry = tarfile.TarInfo(path)
                        entry.mode = info.st_mode & 0o777
                        entry.size = info.st_size
                        archive.addfile(entry, source)
                        if verified is not None and file_identity(os.fstat(source.fileno())) != verified:
                            raise ValueError(f'compiler artifact changed during packing: {path}')
                compressed.flush()
                module_sizes[name] = raw.tell() - start
        descriptor = {'sha256': archive_sha(candidate, None), 'bytes': candidate.stat().st_size,
                      'members': sorted(selected), 'module_sizes': module_sizes}
        if kind != 'combined':
            descriptor['artifact_kind'] = kind
        candidate.replace(output)
    return descriptor


def lake_seed_module(module):
    return (module.package in ('trureturing', 'reg') and not module.plugin_input and not module.extra_builds
            and not module.conditional_backends and not module.shared_builds)


def stage_report_candidates(stage, destination, names, proofs):
    """Expose authenticated archive bytes to the independent verifier outside Lake's live cache."""
    import fcntl
    area = Path('lean-inspector/report-candidates')
    lock_path = area.parent / 'report-candidates.lock'
    if has_unsafe_parent(destination, area / 'member'):
        raise ValueError('unsafe report candidate directory')
    (destination / area).mkdir(parents=True, exist_ok=True)
    fd = os.open(destination / lock_path, os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600)
    with os.fdopen(fd, 'w') as lock:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError('unsafe report candidate lock')
        fcntl.flock(lock, fcntl.LOCK_EX)
        for name in sorted(names):
            zip_path, sidecar, trace = report_paths(name)
            # Readers take the shared lock. After an uncatchable interruption, an
            # absent ZIP is a miss; a later restore can replace the partial triplet.
            (destination / area / zip_path.name).unlink(missing_ok=True)
            for path in (trace, sidecar, zip_path):
                os.replace(stage / path, destination / area / path.name)
        for name, proof in proofs.items():
            target = area / (name + '.classification.json')
            temporary = stage / target
            temporary.parent.mkdir(parents=True, exist_ok=True)
            temporary.write_bytes(json.dumps(proof, separators=(',', ':')).encode('utf-8'))
            os.replace(temporary, destination / target)


def restore_shard(archive, descriptor, members, modules, destination, *, root=Path('.'), kind='combined',
                  compiler_only=(), compiler_hits=None, candidate_layouts=False, lake_seeds=(), report_candidates=(), projection_receipts=False,
                  hash_reader=None, trusted_report_cache=False):
    """Install the requested material from a matching shard or a historical combined shard."""
    if candidate_layouts and kind != 'compiler':
        raise ValueError('optional module candidates require a compiler restore')
    archived_kind = descriptor.get('artifact_kind', 'combined')
    if kind not in ('combined', 'compiler', 'report') or archived_kind not in ('combined', kind):
        raise ValueError(f'cannot restore {kind} from a {archived_kind} module shard')
    if trusted_report_cache and (kind != 'report' or archived_kind != 'report' or report_candidates
                                 or not valid_digest(descriptor.get('sha256', ''))):
        raise ValueError('trusted Report reads require an addressed exact Report archive')
    wanted = set(members)
    candidates = set(report_candidates)
    if candidates and (kind != 'report' or archived_kind != 'report' or not candidates <= wanted):
        raise ValueError('report candidates require a report-only archive and selected members')
    seeds = wanted if kind == 'compiler' else set(compiler_only)
    lake_seeds = set(lake_seeds)
    if lake_seeds and (kind != 'compiler' or not lake_seeds <= wanted):
        raise ValueError('Lake seeds require a compiler-only restore')
    if not seeds <= wanted:
        raise ValueError('compiler-only restore must select requested modules')
    if seeds and kind == 'report':
        raise ValueError('report-only restore cannot install compiler seeds')
    indexed = set(descriptor['members'])
    if not wanted <= indexed or not wanted <= modules.keys():
        raise ValueError('requested module is outside the indexed shard or checkout')
    if (archive.is_symlink() or archive.stat().st_size != descriptor['bytes']
            or archive_sha(archive, None) != descriptor['sha256']):
        raise ValueError('shard length or checksum mismatch')
    if destination.is_symlink() or destination.parent.is_symlink():
        raise ValueError('unsafe restore destination')
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        stage = Path(temporary)
        with tarfile.open(archive, 'r|gz') as bundle:
            entries = iter(bundle)
            header = next(entries, None)
            if (not header or header.name != MANIFEST or not header.isfile()
                    or not 0 < header.size <= 128 * 1024**2):
                raise ValueError('missing shard member manifest')
            manifest = json.load(bundle.extractfile(header))
            if set(manifest) != indexed:
                raise ValueError('shard manifest differs from the version index')
            if 'origins' in descriptor and manifest[min(indexed)].get('compiler_assembly') != {
                    'group': descriptor['group'], 'origins': descriptor['origins']}:
                raise ValueError('physical compiler provenance differs from its archive')
            owners = {}
            grouped = {}
            selected = {}
            for name, row in manifest.items():
                if not NAME.fullmatch(name):
                    raise ValueError('invalid archived module name')
                extra_builds = tuple(Path(safe_path(p)) for p in row.get('extra_builds', []))
                has_report = row.get('report', False)
                if (type(has_report) is not bool or (archived_kind == 'compiler' and has_report)
                        or (archived_kind == 'report' and not has_report)
                        or (name in wanted and name not in seeds and has_report != modules[name].report)
                        or (kind == 'report' and name in wanted and not has_report)):
                    raise ValueError('module report inventory differs from the checkout: ' + name)
                plugin = row.get('plugin_input', False)
                if type(plugin) is not bool or (plugin and archived_kind == 'report'):
                    raise ValueError('invalid native compiler inventory: ' + name)
                module = Module('', Path(), Path(row['build']), extra_builds, plugin_input=plugin)
                if len(set((module.build, *extra_builds))) != 1 + len(extra_builds):
                    raise ValueError('duplicate compiler build path: ' + name)
                if name in wanted:
                    expected = modules[name]
                    if name in lake_seeds:
                        if lake_seed_module(expected) and not plugin and row['build'] == expected.build.as_posix():
                            selected[name] = replace(expected, report=False)
                    else:
                        # A producer's Mathlib-only marker can select only the official variant.
                        if expected.conditional_backends and not extra_builds:
                            expected = replace(expected, extra_builds=())
                        if kind != 'report' and (module.build, extra_builds, plugin) != (
                                expected.build, expected.extra_builds, expected.plugin_input):
                            if not candidate_layouts:
                                raise ValueError('module build path differs from the checkout: ' + name)
                            wanted.remove(name)
                        else:
                            selected[name] = replace(expected, report=False) if name in seeds else expected
                allowed = lean_artifact_paths(name, module)
                if plugin and name not in selected:
                    # A portable sibling may be requested from a publisher on another platform.
                    for platform in ('linux', 'darwin', 'win32'):
                        allowed.update(plugin_paths(name, module, platform))
                paths = {safe_path(p) for p in row['paths']}
                reports = set(report_paths(name)) if has_report else set()
                if 'report_facts' in row:
                    if archived_kind != 'report' or row['report_facts'] is not True:
                        raise ValueError('invalid optional Report facts: ' + name)
                    reports.add(report_fact_path(name))
                if (not paths or len(paths) != len(row['paths']) or not reports <= paths
                        or (archived_kind == 'report' and paths != reports)
                        or not paths <= allowed | reports
                        or owners.keys() & paths):
                    raise ValueError('invalid compiler file inventory: ' + name)
                if kind == 'report':
                    grouped[name] = reports
                elif name in lake_seeds and name in selected:
                    grouped[name] = paths & lean_artifact_paths(name, selected[name])
                    if compiler_path(name, selected[name], 'ir', 'bc') in grouped[name]:
                        # The ordinary trace also owns this native output. Leave the entire facet to Lake.
                        del selected[name]
                else:
                    grouped[name] = paths - reports if name in seeds else paths
                owners.update(dict.fromkeys(paths, name))
            for entry in entries:
                path = safe_path(entry.name)
                owner = owners.pop(path, None)
                if owner is None or entry.type not in (tarfile.REGTYPE, tarfile.AREGTYPE):
                    raise ValueError('invalid archived compiler artifact: ' + str(path))
                if owner in selected and path in grouped[owner]:
                    target = stage / path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with bundle.extractfile(entry) as source, target.open('xb') as output:
                        if copy_chunks(source, output, None) != entry.size:
                            raise ValueError('truncated compiler artifact')
                    target.chmod(entry.mode & 0o777)
            if owners:
                raise ValueError('shard omits indexed compiler artifacts')

        if candidate_layouts:
            # The authenticated archive can describe a historical output set that
            # Lake cannot consume in this checkout. Keep the eligible siblings.
            for name, module in list(selected.items()):
                try:
                    check_outputs(stage, {name: module}, grouped)
                except ValueError:
                    del selected[name]
                else:
                    if module.plugin_input and not plugin_paths(name, module) <= grouped[name]:
                        del selected[name]
        elif kind != 'report':
            check_outputs(stage, selected, grouped)
        # Candidate rows may refer to old sources, claims or exports. Keep them
        # out of the exact restore and let the report driver validate them using
        # its current compiler snapshot and the current input projection.
        for name in candidates:
            del selected[name]
        # The caller authenticates the producer-verified unit against its exact input key.
        # Local traces still need validation when reusing checkout-specific diagnostics.
        invalid_local = set()
        if not trusted_report_cache:
            invalid_local = verify_backend_hashes(root, stage, selected, grouped, destination=destination,
                                                  reports_only=kind == 'report', lake_seeds=lake_seeds,
                                                  hash_reader=hash_reader)
        else:
            local_traces = []
            for name in selected:
                relative = report_paths(name)[2]
                live = destination / relative
                if (not has_unsafe_parent(destination, relative) and not live.is_symlink() and live.is_file()
                        and live.read_bytes() != (stage / relative).read_bytes()):
                    local_traces.append(live)
            if local_traces:
                request = dict(files=[], traces=[], localTraces=[str(path.absolute()) for path in local_traces])
                readings = hash_reader(request) if hash_reader is not None else read_artifact_hashes(root, request)
                invalid_local = {path for path, status in zip(local_traces, readings, strict=True) if status != 'valid'}
        install = set()
        restored = set()
        partial = set()
        for name, module in selected.items():
            missing = set()
            conflicts = set()
            reports = set(report_paths(name)) if module.report else set()
            for path in grouped[name]:
                live = destination / path
                if live.is_symlink() or has_unsafe_parent(destination, path):
                    raise ValueError('unsafe local compiler artifact: ' + str(path))
                if not live.exists():
                    missing.add(path)
                elif not live.is_file():
                    conflicts.add(path)
                elif (module.extra_builds or module.conditional_backends or module.plugin_input or module.report) and path.suffix == '.trace':
                    if live in invalid_local or not traces_match(live, stage / path):
                        conflicts.add(path)
                elif archive_sha(live, None) != archive_sha(stage / path, None):
                    conflicts.add(path)
            if not conflicts:
                install.update(missing)
                restored.add(name)
            elif kind == 'combined' and compiler_hits is not None and conflicts <= reports:
                install.update(missing - reports)
                partial.add(name)
        install_scoped(destination, stage, install, None)
        proofs = ({n: manifest[n]['classification'] for n in wanted if 'classification' in manifest[n]}
                  if kind == 'report' and archived_kind == 'report' and projection_receipts else {})
        if candidates or proofs:
            stage_report_candidates(stage, destination, candidates, proofs)
        # A compiler-only seed can omit the report this checkout still needs.
        # Retain that obligation while adopting the authenticated backend layout.
        if kind != 'report':
            for name in restored | partial:
                modules[name] = replace(modules[name], extra_builds=selected[name].extra_builds)
        if compiler_hits is not None:
            compiler_hits.update(partial)
    return restored


HEX = re.compile(r'[0-9a-f]{16}')
TRANSITIVE = re.compile(r'(.+) transitive imports \((public|meta|all|legacy)\)')
ARTS = {'public': ':importArts', 'meta': ':importArts (meta)',
        'all': ':importAllArts', 'legacy': ':importAllArts'}
PARTS = ('olean', 'olean.server', 'olean.private', 'ir.sig', 'ir')
NIL = '00000000000006bb'


def trace_hash(parts):
    # Lake.Hash.nil and lean_uint64_mix_hash in the pinned Lean runtime.
    multiplier = 0xc6a4a7935bd1e995
    mask = (1 << 64) - 1
    result = int(NIL, 16)
    for item in parts:
        k = (int(item, 16) * multiplier) & mask
        result = ((result ^ k ^ (k >> 47) ^ multiplier) * multiplier) & mask
    return f'{result:016x}'


def pairs(tree):
    return isinstance(tree, list) and all(isinstance(item, list) and len(item) == 2
                                           and isinstance(item[0], str) for item in tree)


def section(tree, name):
    if pairs(tree):
        values = [value for caption, value in tree if caption == name]
        if len(values) == 1:
            return values[0]
    return None


def read_edges(document, modern):
    imports = section(section(document.get('inputs'), 'deps'), 'imports')
    if imports == NIL:
        return []
    if not pairs(imports) or not imports or len(imports) % 2:
        return None
    edges = []
    for (caption, trans), (label, arts) in zip(imports[::2], imports[1::2], strict=True):
        match = TRANSITIVE.fullmatch(caption)
        if not match:
            return None
        name, mode = match.groups()
        if (modern == (mode == 'legacy') or label != name + ARTS[mode]
                or not is_hash(trans) or not is_hash(arts)):
            return None
        edges.append([name, mode, trans, arts])
    return edges


def empty_trace(value):
    if value == NIL:
        return True
    return pairs(value) and all(empty_trace(child) for _, child in value)


def is_hash(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def valid_record(record):
    return (isinstance(record, dict) and set(record) == {'parts', 'imports', 'native'}
            and isinstance(record['parts'], list) and len(record['parts']) in (1, 5)
            and all(is_hash(h) for h in record['parts']) and type(record['native']) is bool
            and isinstance(record['imports'], list)
            and all(isinstance(e, list) and len(e) == 4 and isinstance(e[0], str) and e[0]
                    and isinstance(e[1], str) and e[1] in ARTS
                    and (e[1] == 'legacy') == (len(record['parts']) == 1)
                    and is_hash(e[2]) and is_hash(e[3]) for e in record['imports']))


def trace_record(document, native):
    if (not isinstance(document, dict) or document.get('synthetic') is not False
            or document.get('schemaVersion') != '2025-09-10'):
        return None
    outputs = document.get('outputs')
    if not isinstance(outputs, dict) or type(modern := outputs.get('m')) is not bool:
        return None
    oleans = outputs.get('o')
    if not isinstance(oleans, list) or len(oleans) != (3 if modern else 1):
        return None
    descriptors = [*oleans, outputs.get('rs'), outputs.get('r')] if modern else oleans
    parts = []
    for item, suffix in zip(descriptors, PARTS):
        if not isinstance(item, str) or not re.fullmatch('[0-9a-f]{16}\\.' + re.escape(suffix), item):
            return None
        parts.append(item[:16])
    edges = read_edges(document, modern)
    if edges is None:
        return None
    inputs = document['inputs']
    deps = section(inputs, 'deps')
    # Plugins, dynamic libraries and custom Lake prerequisites have their own
    # products. Their edges are outside the module import graph.
    native |= (not empty_trace(section(inputs, 'libs'))
               or any(not empty_trace(value) for label, value in deps if label != 'imports'))
    return {'parts': parts, 'imports': edges, 'native': native}


def archive_imports(archive, row, modules, names, *, root=None):
    """Read a digest-confirmed archive once. A missing/unsupported trace requires Lake validation."""
    if not set(names) <= set(row['members']) & modules.keys():
        raise ValueError('import evidence requested outside the indexed archive')
    entries = {str(compiler_path(name, modules[name], 'lib/lean', suffix)): (name, suffix)
               for name in names for suffix in ('trace', *PARTS, *(p + '.hash' for p in PARTS))}
    records = dict.fromkeys(names)
    with tempfile.TemporaryDirectory(dir=archive.parent) as temporary:
        directory = Path(temporary)
        files = {}
        sidecars = {}
        with tarfile.open(archive, 'r|gz', bufsize=256 * 1024) as bundle:
            for entry in bundle:
                key = entries.get(entry.name)
                if key is None:
                    continue
                if key in files or key in sidecars or not entry.isfile():
                    raise ValueError('invalid archived compiler artifact: ' + entry.name)
                if key[1].endswith('.hash'):
                    sidecars[key] = bundle.extractfile(entry).read(17)
                    continue
                # Paths from the archive never become local paths.
                output = directory / str(len(files))
                files[key] = output
                with output.open('xb') as stream:
                    shutil.copyfileobj(bundle.extractfile(entry), stream)
        expected = {}
        traces = {}
        for name in names:
            trace = files.get((name, 'trace'))
            if not trace:
                continue
            module = modules[name]
            native = bool(module.extra_builds or module.conditional_backends or module.plugin_input)
            try:
                record = trace_record(json.loads(trace.read_bytes()), native)
            except (ValueError, RecursionError):
                continue
            if record is None:
                continue
            hashes = dict(zip(PARTS, record['parts']))
            if any((name, part) not in files or sidecars.get((name, part + '.hash')) != digest.encode('ascii')
                   for part, digest in hashes.items()):
                continue
            for part, digest in hashes.items():
                expected[name, part] = digest
            traces[name] = trace
            records[name] = record
        if expected:
            request = {'files': [str(files[key].absolute()) for key in expected],
                       'localTraces': [str(path.absolute()) for path in traces.values()],
                       'traces': []}
            output = subprocess.run(['lean', '--run', str(ARTIFACT_HASH_READER)], input=json.dumps(request),
                                    text=True, cwd=root, check=True, stdout=subprocess.PIPE)
            readings = output.stdout.splitlines()
            for ((name, _), digest), actual in zip(expected.items(), readings[:len(expected)], strict=True):
                if digest != actual:
                    records[name] = None
            for name, status in zip(traces, readings[len(expected):], strict=True):
                if status != 'valid':
                    records[name] = None
    return records


def export_hashes(record):
    """Compute the facets determined by this artifact and the archived ordered inputs."""
    parts = record['parts']
    plain = trace_hash(parts[:1])
    outputs = {'public': plain, 'meta': trace_hash([parts[0], *parts[3:]]), 'all': trace_hash(parts)}
    outputs['legacy'] = outputs['all']
    # A legacy module's build sees every import as legacy. A modern module's build
    # uses its declared modes (the same fold used by Lake for 'all'). Other export
    # modes may use different import levels or filter private imports.
    edges = record['imports']
    mode = 'legacy' if len(parts) == 1 else 'all'
    trans = {mode: trace_hash(h for _, _, t, a in edges for h in (t, a))}
    if not edges:
        trans = dict.fromkeys(ARTS, NIL)
    elif all(edge[1] == 'meta' for edge in edges):
        trans['meta'] = trans[mode]
    return outputs, trans


def mismatched_imports(records, graph):
    """Return definite mismatches and modules whose project imports need native Lake validation."""
    mismatches, unknown = set(), set()
    exports = {name: export_hashes(record) for name, record in records.items() if valid_record(record)}
    for name, dependencies in graph.items():
        if name not in exports:
            unknown.add(name)
            continue
        record = records[name]
        edges = record['imports']
        if record['native'] or {e[0] for e in edges if e[0] in graph} != set(dependencies):
            unknown.add(name)
        for dep, mode, trans, arts in edges:
            if dep not in graph:
                continue
            if dep not in exports:
                unknown.add(name)
                continue
            outputs, transitive = exports[dep]
            if outputs[mode] != arts or (mode in transitive and transitive[mode] != trans):
                mismatches.add(name)
            elif mode not in transitive:
                unknown.add(name)
    return mismatches, unknown - mismatches
