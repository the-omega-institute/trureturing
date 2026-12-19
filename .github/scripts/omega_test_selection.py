"""Exercise the selected Omega unit through the ordinary CI detector."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from omega_command import ENV_IN_DIRECTORY


def selected_hits(root, paths, purpose):
    with tempfile.TemporaryDirectory() as temporary:
        manifest = Path(temporary) / "changes"
        output = Path(temporary) / "github-output"
        manifest.write_bytes(b"".join(path.encode("utf-8") + b"\0" for path in paths))
        subprocess.run(
            ["mise", "-C", str(root / "Meta/ci-unit-definition"), "exec", "http:chrono-ci",
             "http:trureturing-ci-detect", "--", *ENV_IN_DIRECTORY, str(root),
             "trureturing-ci-detect", str(manifest)],
            check=True, stdout=subprocess.PIPE,
            env=os.environ | {"GITHUB_EVENT_NAME": {"pull-request": "pull_request", "push": "push"}[purpose],
                              "GITHUB_OUTPUT": str(output), "MISE_ACTIVATE_AGGRESSIVE": "1"},
        )
        hits, = (line.removeprefix("hits=") for line in output.read_text().splitlines() if line.startswith("hits="))
        return json.loads(hits)
