from hashlib import sha256
from pathlib import Path
import json
import tarfile


def summarize(rows):
    assert len(rows) == len({name for name, _, _ in rows})
    material = json.dumps(sorted(rows), ensure_ascii=False, separators=(',', ':')).encode()
    return dict(files=len(rows), projects=sum(name.endswith('.csproj') for name, _, _ in rows),
                sha256=sha256(material).hexdigest())


def archive_payload(archive):
    with tarfile.open(archive) as package:
        rows = []
        for item in package.getmembers():
            assert item.isfile() and item.mode in (0o644, 0o755)
            rows.append((item.name, item.mode, sha256(package.extractfile(item).read()).hexdigest()))
    return summarize(rows)


def installed_payload(previous, directory, removed):
    rows = []
    with tarfile.open(previous) as package:
        for entry in package.getmembers():
            installed = Path(directory) / entry.name
            if entry.name in removed:
                assert not installed.exists(), entry.name
                continue
            assert installed.is_file() and not installed.is_symlink(), entry.name
            mode = 0o755 if installed.stat().st_mode & 0o111 else 0o644
            rows.append((entry.name, mode, sha256(installed.read_bytes()).hexdigest()))
    return summarize(rows)
