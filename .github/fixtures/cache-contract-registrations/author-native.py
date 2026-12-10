"""Compile and run the two published C sources from their adopted locations."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess

fx = Path(__file__).resolve().parent
spec = json.loads((fx / "registration.json").read_bytes())
host = Path.cwd()
exp = host.parent / "trureturing-experiments"
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations/native"
out.mkdir()
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
assert subprocess.check_output(["git","-C",exp,"rev-parse","HEAD"],text=True).strip()==spec["experiment"]
inputs = {key: (exp / path, checksum) for key, (path, checksum) in spec["sources"].items()}
expected = {"curling": (fx / "expected-curling.txt").read_bytes(),
            "woods": b"2 8\n6 48\n14 224\n30 960\n75 1215\n", "three": b""}
record = {}
with TemporaryDirectory() as tmp:
    for key, (src, checksum) in inputs.items():
        data = src.read_bytes()
        assert sha256(data).hexdigest() == checksum
        executable = Path(tmp) / key
        try:
            for phase in ("selected","withdrawn","restored"):
                if phase == "withdrawn":
                    src.unlink()
                if phase == "restored":
                    src.write_bytes(data)
                command = ["cc","-O2","-std=c11",src,"-o",executable]
                build = subprocess.run(command,capture_output=True)
                (out / f"{key}-{phase}-build.stderr").write_bytes(build.stderr)
                row = {"source_sha256":checksum, "build_exit":build.returncode}
                record[f"{key}-{phase}"] = row
                if phase == "withdrawn":
                    assert build.returncode != 0 and src.name.encode() in build.stderr
                    continue
                assert build.returncode == 0, build.stderr
                args = {"curling":["12"]} if key == "curling" else {"woods":["--steps","2","--limit","2000"],"three":["--steps","3","--limit","200000"]}
                for cmd, flags in args.items():
                    run = subprocess.run([executable,*flags],capture_output=True,check=True)
                    assert run.stdout == expected[cmd], (cmd, run.stdout)
                    if cmd != "curling":
                        assert re.search(rb"pairs="+(b"0" if cmd=="three" else b"5")+rb" peak_rss_kb=[1-9]\d*\n$",run.stderr), run.stderr
                    (out / f"{phase}-{cmd}.stdout").write_bytes(run.stdout)
                    (out / f"{phase}-{cmd}.stderr").write_bytes(run.stderr)
                    row[cmd] = sha256(run.stdout).hexdigest()
                if key == "curling":
                    outputs = [subprocess.check_output([executable,"12",str(n),"2"]) for n in (0,1)]
                    counts = [tuple(map(int,re.search(rb"words=(\d+) rotten=(\d+) doubly=(\d+)\n$",o).groups())) for o in outputs]
                    assert [sum(i) for i in zip(*counts)] == [4096,11,0]
                    row["shards"] = counts
        finally:
            src.write_bytes(data)
    assert not subprocess.check_output(["git","-C",exp,"status","--porcelain"])
(out / "accepted.json").write_text(json.dumps(record,indent=2)+"\n")
