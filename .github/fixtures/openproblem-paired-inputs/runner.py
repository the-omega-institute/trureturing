"""Exercise the reviewed package pair using the released broker built for this ARM runner."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from replay import architecture, downloaded, exercise


def main(fixture, checkout, output):
    assert architecture() == "aarch64"
    config = json.loads((fixture / "inputs.json").read_bytes())
    with tempfile.TemporaryDirectory(dir=output.parent) as folder:
        work = Path(folder)
        assets = work / "assets"
        assets.mkdir()
        for item in config["release"]["files"].values():
            downloaded(item["download"], assets / item["asset"], item["sha256"])
        host = checkout
        expected = subprocess.check_output(["git", "-C", host, "rev-parse", "HEAD^"], text=True).strip()
        assert expected == config["host_base"]
        subprocess.run(["git", "-C", host, "switch", "-C", "dev", expected], check=True)
        subprocess.run(["git", "-C", host, "remote", "set-url", "origin", str(host)], check=True)
        subprocess.run(["git", "-C", host, "update-ref", "refs/remotes/origin/dev", expected], check=True)
        assert (host / ".config/mise/conf.d/reg-workspace.toml").is_file()
        archives = {label: fixture / (label + ".tar.gz") for label in ("before", "after")}
        findings = exercise(config, host, output, archives, assets)
        assert sorted(findings["calls"]) == config["expected_calls"]
        assert findings["archives"] == {label: pin["sha256"] for label, pin in config["pins"].items()}


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
