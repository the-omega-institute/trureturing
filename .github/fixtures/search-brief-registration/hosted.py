"""Exercise the historical renderer and the two independently released search-brief commands."""
import hashlib
import json
import subprocess

from cold_search_brief import qualify_checkout
from registration_host_controls import exercise


def historical(root, out, env, selection):
    for path, expected in selection["historical_inputs"].items():
        assert hashlib.sha256((root / path).read_bytes()).hexdigest() == expected
    cases = {"golden": ["--selftest"], "usage": [], "unknown-track": ["test-seat", "out.md", "other"],
             "deep-window": ["test-seat", "out.md", "deep", "2601"],
             "invalid-window": ["test-seat", "out.md", "quick", "not-a-month"]}
    observations = {}
    for name, args in cases.items():
        command = ["/bin/bash", selection["pattern"], *args]
        run = subprocess.run(command, cwd=root, capture_output=True, env=env | {"PYTHONDONTWRITEBYTECODE": "1"})
        observed = dict(exit=run.returncode, stdout=run.stdout.decode(), stderr=run.stderr.decode())
        assert observed == selection["historical_checks"][name], (name, observed)
        observations[name] = observed
    (out / "historical-renderer.json").write_text(json.dumps(observations, indent=2) + "\n")


def retired(root, out, selection):
    # The FILEMAP controls supplied origin/dev. The historical renderer installs
    # its own frozen origin/dev from the original Markdown comparison.
    ref = "refs/remotes/origin/dev"
    subprocess.run(["git", "-C", root, "update-ref", "-d", ref, selection["base"]], check=True)
    try:
        payload = qualify_checkout(root, out, selection["brief"])
    finally:
        subprocess.run(["git", "-C", root, "update-ref", ref, selection["base"]], check=True)
    (out / "search-brief-verified.json").write_text(json.dumps(payload, indent=2) + "\n")


exercise("search-brief-registration-evidence", historical, retired)
