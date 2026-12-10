"""Authenticate existing direct and registered FILEMAP readings on this exact selected tree."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json, os, platform, subprocess
fx=Path(__file__).resolve().parent
spec=json.loads((fx/"registration.json").read_bytes())
record=json.loads((fx/"census-source.json").read_bytes())
system="macos-26" if platform.system()=="Darwin" else "ubuntu-24.04-arm"
asset=record["platforms"][system]
raw=subprocess.check_output(["gh","api","--allow-escape-sequences","repos/the-omega-institute/trureturing/actions/artifacts/"+str(asset["artifact"])+"/zip"])
assert "sha256:"+sha256(raw).hexdigest()==asset["digest"]
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations";out.mkdir()
with ZipFile(BytesIO(raw)) as z:
    accepted=json.loads(z.read("accepted.json"))
    for label,state in spec["states"].items():
        assert accepted["states"][label]["tree"]==state["tree"]
        assert accepted["states"][label]["count"]==len(state["diagnostics"])
        for route in ("direct","registered"):
            files=[f"{label}-{route}."+name for name in ("stdout","stderr")]
            contents=[z.read(f) for f in files]
            assert sorted(s.decode() for s in b"\n".join(contents).splitlines() if s.startswith(b"FILEMAP-"))==state["diagnostics"]
            for f,data in zip(files,contents):(out/f).write_bytes(data)
    (out/"accepted.json").write_bytes(z.read("accepted.json"))
(out/"census-source.json").write_text(json.dumps(dict(run=record["run"],asset=asset)))
