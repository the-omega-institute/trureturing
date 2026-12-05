"""Save finished Lake compiler outputs changed since the immutable project seed was restored."""
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools/scripts/worktree'))
from lean_actions_shards import archive_sha, extract_payload, install_continuation, transport_payload, write_payload
from lean_cache_release import cache_guard
from lean_release_index import valid_artifact_description

BUILD = ROOT / '.lake/build'
PACKAGES = ('', 'reg', 'lean-inspector/interface', 'lean-inspector/producer', 'lean-inspector/reg')
FIELDS = {'o': ('olean', 'olean.server', 'olean.private'), 'i': ('ilean',),
          'c': ('c',), 'b': ('bc',), 'r': ('ir',), 'rs': ('ir.sig',)}


def trace_files():
    for package in PACKAGES:
        base = BUILD / package
        for tree in ('bin', 'lib/lean', 'ir'):
            directory = base / tree
            for path in directory.rglob('*.trace'):
                if path.is_file() and not path.is_symlink():
                    yield base, tree, path


def version(path):
    info = path.stat()
    return [info.st_ino, info.st_size, info.st_mtime_ns]


def output_group(base, tree, trace):
    metadata = json.loads(trace.read_bytes())
    outputs = metadata.get('outputs') if isinstance(metadata, dict) else None
    files = [trace]
    if tree == 'lib/lean' and isinstance(outputs, dict):
        if not valid_artifact_description(outputs) or outputs.keys() - (FIELDS.keys() | {'m'}):
            return []
        stem = trace.relative_to(base / tree).with_suffix('')
        for key, extensions in FIELDS.items():
            if key not in outputs:
                continue
            values = outputs[key] if key == 'o' else [outputs[key]]
            if not isinstance(values, list) or not values:
                return []
            for descriptor in values:
                if not isinstance(descriptor, str):
                    return []
                digest, _, extension = descriptor.partition('.')
                if extension not in extensions:
                    return []
                directory = 'ir' if key in ('c', 'b') else tree
                files.extend(verified_output(base / directory / (str(stem) + '.' + extension), digest))
    elif tree in ('bin', 'ir') and isinstance(outputs, str):
        files.extend(verified_output(trace.with_suffix(''), outputs.partition('.')[0]))
    else:
        return []
    # Lake writes the successful trace after its outputs. A subsequent interrupted
    # rebuild must not validate new bytes using the preceding successful trace.
    completed = trace.stat().st_mtime_ns
    return files if all(p.stat().st_mtime_ns <= completed for p in files) else []


def verified_output(path, digest):
    sidecar = Path(str(path) + '.hash')
    if (not re.fullmatch('[0-9a-f]{16}', digest) or not path.is_file() or path.is_symlink()
            or sidecar.is_symlink() or sidecar.read_text().strip() != digest):
        raise ValueError('incomplete Lake output')
    return [path, sidecar]


def identity():
    coordinates = ('GITHUB_REPOSITORY', 'GITHUB_REF', 'GITHUB_SHA', 'GITHUB_RUN_ID', 'RUNNER_OS', 'RUNNER_ARCH')
    return {key: os.environ[key] for key in coordinates}


def seeds():
    return {key: os.environ[key] for key in ('PROJECT_SEED', 'DEPENDENCY_SEED')}


def run(operation, directory, *, expected_identity=None, expected_seeds=None):
    baseline = directory.parent / 'report-preparation-baseline.json'
    if operation == 'mark':
        with cache_guard(ROOT, shared=True):
            baseline.write_text(json.dumps({str(p.relative_to(BUILD)): version(p) for _, _, p in trace_files()}))
        return
    record = directory / 'manifest.json'
    if operation in ('save', 'changed'):
        before = json.loads(baseline.read_text())
        files = set()
        groups = 0
        with (nullcontext() if operation == 'changed' else cache_guard(ROOT, shared=True)):
            for base, tree, path in trace_files():
                if before.get(str(path.relative_to(BUILD))) == version(path):
                    continue
                try:
                    group = output_group(base, tree, path)
                except (ValueError, FileNotFoundError):
                    # An interrupted child can leave an unfinished trace or output.
                    continue
                if group:
                    if operation == 'changed':
                        return
                    groups += 1
                    files.update(str(p.relative_to(BUILD)) for p in group)
            if not files:
                if operation == 'changed':
                    raise SystemExit(1)
                print('LEAN_REPORT_PROGRESS groups=0 bytes=0', flush=True)
                return
            digest = write_payload(ROOT, BUILD, files)
            directory.mkdir(parents=True, exist_ok=True)
            archive = directory / 'outputs.tar.gz'
            shutil.move(ROOT / transport_payload(digest), archive)
            record.write_text(json.dumps({'identity': identity(), 'seeds': seeds(), 'sha256': digest, 'groups': groups,
                                          'files': len(files)}))
            print(f'LEAN_REPORT_PROGRESS groups={groups} files={len(files)} bytes={archive.stat().st_size}')
        return
    if operation != 'restore':
        raise ValueError('expected mark, save or restore')
    header = json.loads(record.read_text())
    if header['identity'] != (expected_identity or identity()):
        raise ValueError('report preparation checkpoint has a different source, run or platform')
    if header['seeds'] != (expected_seeds or seeds()):
        print('LEAN_REPORT_PROGRESS restored=0 reason=native-seed-changed')
        return
    archive = directory / 'outputs.tar.gz'
    if archive_sha(archive, None) != header['sha256']:
        raise ValueError('report preparation checkpoint digest mismatch')
    allowed = [str(Path('.lake/build') / package / tree) for package in PACKAGES for tree in ('bin', 'ir', 'lib/lean')]
    with cache_guard(ROOT), tempfile.TemporaryDirectory(dir=ROOT / '.lake') as temp:
        stage = Path(temp)
        paths = set()
        extract_payload(archive, stage / 'new', allowed, paths)
        if not paths or len(paths) != header['files']:
            raise ValueError('incomplete report preparation checkpoint')
        install_continuation(BUILD, stage / 'new', paths, stage / 'old')
    print(f'LEAN_REPORT_PROGRESS restored={len(paths)} bytes={archive.stat().st_size}', flush=True)
    return len(paths)


def recover_216(directory):
    """Restore the pinned common checkpoints across the driver-only revision."""
    original = "094b75dccbd5496cce0e53b40eee25b761735d29"
    source_run = 47522995970
    old_ref = "refs/heads/integration-ci-lean-stage-build-216-fixed-tests"
    new_ref = "refs/heads/integration-ci-lean-stage-build-216-fixed-resource-tests"
    current = identity()
    if (current["GITHUB_REPOSITORY"], current["GITHUB_REF"], current["RUNNER_OS"],
            current["RUNNER_ARCH"], os.environ["STAGE"], os.environ["GITHUB_EVENT_NAME"],
            os.environ["GITHUB_REF_PROTECTED"], os.environ.get("LEAN_LAYER_TARGETS", "").strip()) != (
            "the-omega-institute/trureturing", new_ref, "Linux", "ARM64", "common", "workflow_dispatch", "true", ""):
        raise ValueError("recovery requires the protected #216 full common layer")
    checkout = subprocess.check_output(("git", "rev-parse", "HEAD", "HEAD^"), text=True).splitlines()
    if checkout != [current["GITHUB_SHA"], original]:
        raise ValueError("recovery source must be the direct driver-only child of the original compiler")
    edits = subprocess.check_output(("git", "diff", "--name-only", original, checkout[0]), text=True).splitlines()
    if edits != [
        ".github/actions/lean-compile-checkpoint/run.mjs",
        ".github/actions/lean-report-compile-checkpoint/progress.py",
        ".github/workflows/ci-lean-release-compile.yml",
    ]:
        raise ValueError("the protected recovery changed compiler inputs")
    prior_identity = current | {"GITHUB_REF": old_ref, "GITHUB_SHA": original, "GITHUB_RUN_ID": str(source_run)}
    project_key = hashlib.sha256(json.dumps([original, "common", []], separators=(",", ":")).encode()).hexdigest()
    prior_seeds = seeds() | {"PROJECT_SEED": project_key}
    prefix = f"repos/{current['GITHUB_REPOSITORY']}/actions"
    pages = subprocess.check_output(("gh", "api", "--paginate", "--slurp",
                                     f"{prefix}/runs/{source_run}/artifacts?per_page=100"), timeout=60)
    rows = {row["id"]: row for page in json.loads(pages) for row in page["artifacts"]}
    for artifact, name, size, digest in RECOVERY_216:
        row = rows.get(artifact)
        if row is None or row["expired"]:
            print(f"LEAN_LAYER_RECOVERY unavailable={artifact} stage=common reason=missing-or-expired", flush=True)
            continue
        owner = row["workflow_run"]
        if ((row["name"], row["size_in_bytes"], row["digest"]) != (name, size, "sha256:" + digest)
                or (owner["id"], owner["head_sha"], owner["head_branch"],
                    owner["repository_id"], owner["head_repository_id"]) !=
                    (source_run, original, old_ref.removeprefix("refs/heads/"), 1296799024, 1296799024)):
            raise ValueError(f"checkpoint {artifact} has different provenance or archive digest")
        with tempfile.TemporaryDirectory(prefix="recovery-216-", dir=directory) as scratch:
            scratch = Path(scratch)
            archive = scratch / "artifact.zip"
            with archive.open("wb") as output:
                response = subprocess.run(("gh", "api", f"{prefix}/artifacts/{artifact}/zip"),
                                          stdout=output, stderr=subprocess.PIPE, text=True, timeout=180)
            if response.returncode:
                if re.search(r"HTTP (?:404|410)\b", response.stderr):
                    print(f"LEAN_LAYER_RECOVERY unavailable={artifact} stage=common reason=download-unavailable", flush=True)
                    continue
                raise RuntimeError(f"cannot download checkpoint {artifact}: {response.stderr.strip()}")
            with archive.open("rb") as stream:
                if archive.stat().st_size != size or hashlib.file_digest(stream, "sha256").hexdigest() != digest:
                    raise ValueError(f"checkpoint {artifact} ZIP size or digest differs")
            with zipfile.ZipFile(archive) as bundle:
                if sorted(bundle.namelist()) != ["manifest.json", "outputs.tar.gz"]:
                    raise ValueError(f"checkpoint {artifact} ZIP envelope differs")
                for filename, maximum in (("manifest.json", 65536), ("outputs.tar.gz", size)):
                    if bundle.getinfo(filename).file_size > maximum:
                        raise ValueError(f"checkpoint {artifact} ZIP member exceeds its bound")
                    with bundle.open(filename) as source, (scratch / filename).open("xb") as output:
                        shutil.copyfileobj(source, output)
            files = run("restore", scratch, expected_identity=prior_identity, expected_seeds=prior_seeds)
            if files is None:
                print(f"LEAN_LAYER_RECOVERY unavailable={artifact} stage=common reason=seed-changed", flush=True)
            else:
                print(f"LEAN_LAYER_RECOVERY restored={artifact} bytes={size} files={files} stage=common", flush=True)


RECOVERY_216 = (
    (15935066199, 'lean-compile-progress-47522995970-common-1-1', 101527063, 'cffe7f0a5e9644b47a852041bb49c3490d8033aa17c3dc43707ebfddddffda78'),
    (15934629870, 'lean-compile-progress-47522995970-common-1-2', 116855579, '43012ac981fe0e3be19a32e9a9b8315bedb7646238bb0421680810bd71c01490'),
    (15935747301, 'lean-compile-progress-47522995970-common-1-3', 82688756, 'e6abdcd42a8eb326276028ad7c2c2f1464f35a14c620f11d6a552b18e8d68085'),
    (15936197934, 'lean-compile-progress-47522995970-common-1-4', 19272250, '4111ff8875dcfa0dd972e54a9b84ef96faca37e4059ccf4469e301ba52bd64f2'),
    (15936668553, 'lean-compile-progress-47522995970-common-1-5', 15009990, '27253cdea049e4dfea347db2d546741d05cffe712bddb33dc4f56df9a3e824a8'),
    (15937890540, 'lean-compile-progress-47522995970-common-1-6', 11151643, '16f5268a2b44c728b9c07151ccd06ad165266da9f0e0fd289bc4fe9314f81fc3'),
    (15938843034, 'lean-compile-progress-47522995970-common-2-1', 104492711, '4cf1264cad6ab6ba8676c013e48a8375ea2eeef56e51cdaed7e85379ceaafc17'),
    (15940015574, 'lean-compile-progress-47522995970-common-2-2', 111945656, 'ea0b5bd477c7fc4de80cff5fe5cb90b5ff65b1d8460a18e3989cd42d40861606'),
    (15940157075, 'lean-compile-progress-47522995970-common-2-3', 80794268, '40eb9bcca2fc99caaf1c38fc00f37247dd2befebbf5dd4ba8bf3e352842c8aa1'),
    (15940498455, 'lean-compile-progress-47522995970-common-2-4', 40145318, '80740c2363ab4a06e1efea9e6b398fde676a060d200257772b57ed61d926a47c'),
)


if __name__ == '__main__':
    operation, directory = sys.argv[1], Path(sys.argv[2])
    if operation == 'recover-216':
        recover_216(directory)
    else:
        run(operation, directory)
