"""Exercise both Make callers on the bundled and aggregate-free registration states."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tarfile



def exercise(evidence_dir, historical, retired):
    here = Path(__file__).resolve().parent
    selection = json.loads((here / "selection.json").read_bytes())
    root = Path.cwd()
    out = Path(os.environ["RUNNER_TEMP"]) / evidence_dir
    out.mkdir()
    pattern = selection["pattern"]
    mode = os.environ["SUBJECT"]
    registry = Path("Meta/FILEMAP.toml")
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_CEILING_PATHS": str(root.parent),
                        "MISE_ACTIVATE_AGGRESSIVE": "1"}


    def git(*args):
        return subprocess.check_output(["git", *args])


    def measure(label):
        assert not git("status", "--porcelain")
        result = {}
        for entry, argv in (("direct", ["make", "filemap-conform"]), ("registered", ["make", "ci-unit", "UNIT=filemap"])):
            run = subprocess.run(argv, env=env, capture_output=True, timeout=2400)
            for stream in ("stdout", "stderr"):
                (out / f"{label}-{entry}.{stream}").write_bytes(getattr(run, stream))
            lines = sorted(line.decode() for line in (run.stdout + b"\n" + run.stderr).splitlines() if line.startswith(b"FILEMAP-"))
            assert len(lines) == len(set(lines)) and run.returncode == (2 if lines else 0)
            result[entry] = lines
        assert result["direct"] == result["registered"] and not git("status", "--porcelain")
        if mode == "retired":
            assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
            assert not list(Path("build/tools-releases").glob("*.tar.gz"))
        return result


    git("update-ref", "refs/remotes/origin/dev", selection["base"])
    states = {}
    if mode == "candidate":
        assert git("rev-parse", "HEAD").decode().strip() == selection["base"]
        subprocess.run(["make", "install-tools"], env=env, check=True)
        assert json.loads(Path("Meta/tools-release.json").read_bytes()) == selection["pin"]
        archive = Path("build/tools-releases") / (selection["pin"]["sha256"] + ".tar.gz")
        with archive.open("rb") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == selection["pin"]["sha256"]
        with tarfile.open(archive) as package:
            script = Path(pattern).read_bytes()
            assert package.extractfile(pattern).read() == script and hashlib.sha256(script).hexdigest() == selection["legacy_sha256"]
        historical(root, out, env, selection)
        states["historical"] = measure("historical")
        assert not states["historical"]["direct"]
        before = registry.read_bytes()
        line, = [row for row in before.splitlines(keepends=True) if f'pattern = "{pattern}"'.encode() in row]
        registry.write_bytes(before.replace(line, b""))
        git("add", "--", str(registry))
        git("-c", "user.name=Qualification", "-c", "user.email=qualification@invalid", "commit", "-qm", "Exercise the historical script registration")
        states["withdrawn"] = measure("withdrawn")
        assert any(line.startswith("FILEMAP-UNCLASSIFIED " + pattern + ":") for line in states["withdrawn"]["direct"])
        git("checkout", "-q", "--detach", selection["base"])
        states["restored"] = measure("restored")
        assert states["restored"] == states["historical"]
    else:
        binding = selection["binding"]
        assert mode == "retired" and git("rev-parse", "HEAD").decode().strip() == binding["retired"]
        states["selected"] = measure("selected")
        changed, = [row for row in git("show", selection["base"] + ":" + str(registry)).splitlines(keepends=True)
                    if f'pattern = "{pattern}"'.encode() in row]
        previous = selection["previous"]["retired"]
        git("fetch", "-q", "--depth=1", "--no-tags", "origin", previous)
        git("checkout", "-q", "--detach", previous)
        assert changed in registry.read_bytes().splitlines(keepends=True)
        states["rollback"] = measure("rollback")
        empty = "FILEMAP-PATTERN-EMPTY " + pattern + ": non-run-local FILEMAP pattern matches no tracked repository path"
        assert set(states["rollback"]["direct"]) - set(states["selected"]["direct"]) == {empty}
        assert len(states["rollback"]["direct"]) == len(states["selected"]["direct"]) + 1
        git("checkout", "-q", "--detach", binding["retired"])
        states["restored"] = measure("restored")
        assert states["restored"] == states["selected"]
        retired(root, out / "native", selection)
        assert not git("status", "--porcelain") and not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
    (out / "verified.json").write_text(json.dumps(dict(controller=os.environ["GITHUB_SHA"], mode=mode,
        system=platform.system(), arch=platform.machine(), states=states, binding=selection["binding"])) + "\n")
