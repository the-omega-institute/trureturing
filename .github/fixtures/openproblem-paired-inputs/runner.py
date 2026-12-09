"""Exercise the reviewed package pair using the released broker built for this ARM runner."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from replay import architecture, downloaded, exercise, INSTALLER


def main(fixture, checkout, output):
    assert architecture() == "aarch64"
    config = json.loads((fixture / "inputs.json").read_bytes())
    with tempfile.TemporaryDirectory(dir=output.parent) as folder:
        work = Path(folder)
        assets = work / "assets"
        assets.mkdir()
        for item in config["release"]["files"].values():
            downloaded(item["download"], assets / item["asset"], item["sha256"])
        host = work / "host"
        subprocess.run(["git", "init", "-q", "-b", "dev", host], check=True)
        subprocess.run(["git", "-C", host, "-c", "user.name=Fixture",
                        "-c", "user.email=fixture@invalid", "commit", "--allow-empty",
                        "-qm", "Prepare isolated OpenProblem installer fixture"], check=True)
        subprocess.run(["git", "-C", host, "remote", "add", "origin", str(host)], check=True)
        installer = host / INSTALLER
        installer.parent.mkdir(parents=True)
        shutil.copyfile(checkout / INSTALLER, installer)
        archives = {label: fixture / (label + ".tar.gz") for label in ("before", "after")}
        findings = exercise(config, host, output, archives, assets)
        assert sorted(findings["calls"]) == config["expected_calls"]
        assert findings["archives"] == {label: pin["sha256"] for label, pin in config["pins"].items()}


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
