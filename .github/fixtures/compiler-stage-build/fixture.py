"""Run the producer's real Lake fixture with the host replay inputs."""

import importlib.util
from pathlib import Path
import shutil
import sys
import tarfile

producer, source, executable, archive, data, results = map(Path, sys.argv[1:])
spec = importlib.util.spec_from_file_location("producer_fixture", producer)
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)
sdk_files = (".editorconfig", "Directory.Build.props", "Directory.Packages.props", "global.json")
fixture.ROOT_FILES += tuple(path for path in sdk_files if path not in fixture.ROOT_FILES)
# Supply the historical progress imports for the retired fixture before the
# producer's runner calls the action. The installed route uses its own tools.
real_run = fixture.run
def run(root, *args, **kwargs):
    if len(args) > 3 and Path(args[3]).name == "replay.py" and "--retired" in args:
        with tarfile.open(archive) as packaged:
            for entry in packaged.getmembers():
                path = Path(entry.name)
                if entry.isfile() and path.parent == Path("tools/scripts/worktree") and path.suffix == ".py":
                    target = root / path
                    if not target.exists():
                        target.parent.mkdir(parents=True, exist_ok=True)
                        with packaged.extractfile(entry) as contents, target.open("xb") as out:
                            shutil.copyfileobj(contents, out)
    return real_run(root, *args, **kwargs)

fixture.run = run
sys.argv = [str(producer), str(source), str(executable), "--aggregate", str(archive),
            "--action-data", str(data), "--action-results", str(results)]
fixture.main()
