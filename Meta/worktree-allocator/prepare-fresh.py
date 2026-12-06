"""Prepare the pinned StrataLint solution in a contributor's new checkout."""
import contextlib
import hashlib
import io
import json
import os
import platform
import re
import stat
import subprocess
import sys
import uuid
import tarfile
from pathlib import Path, PurePosixPath

PROFILE = Path("Meta/worktree-allocator/restore")
TOOL = "http:trureturing-restore-archive"
ARCHIVE = "stratalint-restore-inputs.tar.gz"


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root)


def check(source, base, reference):
    # Older bases require their own backend and installation policy.
    present = subprocess.run(["git", "cat-file", "-e", f"{base}:{PROFILE}/mise.toml"], cwd=source,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if present.returncode:
        raise SystemExit(78)
    ignore = git(source, "show", f"{base}:.gitignore").decode().splitlines()
    if not {".caller-review-prompt.md", ".echo-review.md", ".sshx-*"}.issubset(ignore):
        raise SystemExit(78)
    raw = git(source, "show", f"{base}:lake-manifest.json")
    packages = json.loads(raw)["packages"]
    revisions = [p.get("rev") for p in packages if p.get("name") == "mathlib"]
    if len(revisions) != 1 or not re.fullmatch("[0-9a-f]{40}", revisions[0] or ""):
        raise SystemExit(78)
    revision = revisions[0]
    distance = subprocess.run(["git", "rev-list", "--count", "--end-of-options", "HEAD.." + reference],
                              cwd=source, stdout=subprocess.PIPE, check=False)
    behind = int(distance.stdout) if distance.returncode == 0 else None
    lake = source / ".lake"
    cache = "absent"
    if lake.is_dir():
        cache = "mismatch"
        stamp = lake / ".stratalint-lean-cache-stamp.json"
        try:
            record = json.loads(stamp.read_bytes())
        except (ValueError, OSError):
            record = {}
        arch = {"x86_64": "x64", "aarch64": "arm64"}.get(platform.machine(), platform.machine())
        if isinstance(record, dict) and all(record.get(k) == value for k, value in
              {"schema": "stratalint-lean-cache-v2", "mathlib_revision": revision,
               "os": platform.system().lower(), "arch": arch}.items()):
            cache = "match"
    parts = []
    if behind is not None and behind > 0:
        parts.append(f"is {behind} commit{'s' if behind != 1 else ''} behind {reference}")
    if cache == "absent":
        parts.append("has no Lean build cache")
    if cache == "mismatch":
        parts.append("has a Lean build cache built for different pins")
    warning = ""
    if parts:
        warning = (f"WARNING donor {source} {' and '.join(parts)}.\n"
                   f"        Only the cache is affected; this worktree still branches from {reference}.\n"
                   "        It will provision its own cache, which works and just costs more.\n"
                   f"        To warm the donor:  cd {source} && git pull --ff-only && make lean\n")
    return {"pin_sha256": "sha256:" + hashlib.sha256(revision.encode("ascii")).hexdigest(),
            "donor_behind_base": behind, "donor_cache_pin": cache, "warning": warning}


def archive_data(source, target, base):
    # The platform-independent profile selects the original compressed bytes. Verify them again on reuse.
    profile = target / PROFILE
    pin = profile / "mise.toml"
    if pin.resolve(strict=True) != pin:
        raise ValueError("restore profile has a symbolic link")
    expected = git(source, "show", f"{base}:{PROFILE}/mise.toml")
    if pin.read_bytes() != expected:
        raise ValueError("restore profile differs from selected commit")
    config = expected.decode()
    checksums = re.findall(r'^checksum = "sha256:([0-9a-f]{64})"$', config, re.M)
    if len(checksums) != 1:
        raise ValueError("missing restore archive digest")
    cmd = ["mise", "-C", profile]
    subprocess.run([*cmd, "install", TOOL], check=True, stdout=sys.stderr)
    location = Path(subprocess.check_output([*cmd, "where", TOOL], text=True).strip())
    archive = location / ARCHIVE
    if not location.is_absolute() or location.is_symlink() or not stat.S_ISREG(archive.lstat().st_mode):
        raise ValueError("invalid installed restore archive")
    data = archive.read_bytes()
    if hashlib.sha256(data).hexdigest() != checksums[0]:
        raise ValueError("installed restore archive digest differs")
    return data


@contextlib.contextmanager
def parent_directory(root, parts):
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
    fd = os.open(root, flags)
    try:
        for name in parts:
            try:
                os.mkdir(name, mode=0o755, dir_fd=fd)
            except FileExistsError:
                pass
            child = os.open(name, flags, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


def install_member(directory, name, content):
    try:
        existing = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
    except FileNotFoundError:
        # An interrupted write can leave a staging file, never a partial published member.
        stage = ".restore-" + uuid.uuid4().hex
        fd = os.open(stage, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644, dir_fd=directory)
        try:
            with os.fdopen(fd, "wb") as stream:
                stream.write(content)
            os.link(stage, name, src_dir_fd=directory, dst_dir_fd=directory, follow_symlinks=False)
        finally:
            os.unlink(stage, dir_fd=directory)
    else:
        with os.fdopen(existing, "rb") as stream:
            if not stat.S_ISREG(os.fstat(existing).st_mode) or stream.read(len(content) + 1) != content:
                raise ValueError(f"contributor file differs from restore input {name}")


def project(target, data):
    members = set()
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        for member in archive:
            rel = PurePosixPath(member.name)
            if (not member.isfile() or len(rel.parts) < 2 or rel.parts[0] != "tools"
                    or ".." in rel.parts or rel in members or str(rel) != member.name):
                raise ValueError("invalid restore archive member")
            with parent_directory(target, rel.parts[:-1]) as directory:
                install_member(directory, rel.name, archive.extractfile(member).read())
            members.add(rel)
    return [target / rel.parent / "obj/project.assets.json" for rel in members if rel.suffix == ".csproj"]


def prepare(source, target, base):
    assets = project(target, archive_data(source, target, base))
    for asset in assets:
        obj = asset.parent
        if obj.is_symlink() or (obj.exists() and not obj.is_dir()) or any(p.is_symlink() for p in obj.rglob("*")):
            raise ValueError(f"restore output contains a symbolic link or occupied directory {obj}")
    subprocess.run(["dotnet", "restore", "tools/StrataLint.sln", "--locked-mode", "--disable-build-servers"],
                   cwd=target, check=True, stdout=sys.stderr)
    if not assets or any(not path.is_file() for path in assets):
        raise ValueError("locked restore did not produce all project assets")
    return {"dotnet_restore": "restored"}


def present():
    for line in sys.stdin:
        row = json.loads(line)
        if row.get("event") == "worktree_init":
            facts = row.pop("validation")
            sys.stderr.write(facts.pop("warning"))
            row.update(facts)
            row.update(row.pop("preparation"))
            row["halfbuilt_recovered"] = False
        print(json.dumps(row, separators=(",", ":")))


if __name__ == "__main__":
    if sys.argv[1:] == ["present"]:
        present()
    else:
        phase, source, target, base, reference = sys.argv[1:]
        if phase == "check":
            result = check(Path(source), base, reference)
        elif phase == "prepare":
            result = prepare(Path(source), Path(target), base)
        else:
            raise ValueError("unknown worktree preparation phase")
        print(json.dumps(result))
