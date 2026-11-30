"""Pass the exact published archive and its independent record to the offline verifier."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile


def verify(assets, verifier, expected):
    record_name = "truth-release-publication.v1.json"
    record = (assets / record_name).read_bytes()
    digest = json.loads(record)["release_digest"]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest) or (expected and digest != expected):
        raise ValueError("unexpected Truth release identity")
    archive = assets / ("truth-release-" + digest.removeprefix("sha256:") + ".tar.gz")
    with tempfile.TemporaryDirectory() as temp, tarfile.open(archive, "r|gz") as entries:
        root = Path(temp)
        for entry in entries:
            if entry.isdir() and entry.name in (".", "./"):
                continue
            name = entry.name.removeprefix("./")
            if not entry.isreg() or not name or name in (".", "..") or "/" in name or "\\" in name:
                raise ValueError("expected regular top-level Truth release files")
            with (root / name).open("xb") as output, entries.extractfile(entry) as source:
                shutil.copyfileobj(source, output)
        if (root / record_name).read_bytes() != record:
            raise ValueError("the separate publication record differs from the bundled record")
        subprocess.run(["dotnet", verifier, root, digest], check=True)


if __name__ == "__main__":
    verify(Path(sys.argv[1]), Path(sys.argv[2]).resolve(), sys.argv[3])
