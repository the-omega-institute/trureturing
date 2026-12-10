"""Apply the already-measured states and authenticate their original per-platform FILEMAP output."""
from base64 import b64decode
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json,os,platform,subprocess
fx=Path(__file__).resolve().parent
binding=json.loads((fx/"research-binding.json").read_bytes())
source=json.loads((fx/"verified-census-artifacts.json").read_bytes())
system="macos-26" if platform.system()=="Darwin" else "ubuntu-24.04-arm"
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations";out.mkdir()
def git(*args,stdin=None):return subprocess.check_output(["git",*args],input=stdin).decode().strip()
assert git("rev-parse","HEAD^{tree}")==binding["predecessor_tree"]
asset=source["platforms"][system]
raw=subprocess.check_output(["gh","api","--allow-escape-sequences","repos/the-omega-institute/trureturing/actions/artifacts/"+str(asset["id"])+"/zip"])
assert "sha256:"+sha256(raw).hexdigest()==asset["digest"]
with ZipFile(BytesIO(raw)) as archive:
    accepted=json.loads(archive.read("accepted.json"))
    for label,state in binding["states"].items():
        if label=="previous" and binding.get("installation"):
            git("apply","--index","-",stdin=b64decode((fx/binding["installation"]).read_bytes(),validate=True))
            assert git("write-tree")==binding["previous_tree"]
            git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Authenticate installed release")
        if state["patch"]:
            git("apply","--index","-",stdin=b64decode((fx/state["patch"]).read_bytes(),validate=True))
            assert git("write-tree")==state["tree"]
            git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm",state["patch"])
        assert git("rev-parse","HEAD^{tree}")==accepted["states"][label]["tree"]==state["tree"]
        assert accepted["states"][label]["count"]==len(state["diagnostics"])
        for route in ("direct","registered"):
            prefix=label+"-"+route
            stdout=archive.read(prefix+".stdout");stderr=archive.read(prefix+".stderr")
            assert sorted(s.decode() for s in (stdout+b"\n"+stderr).splitlines() if s.startswith(b"FILEMAP-"))==state["diagnostics"]
            (out/(prefix+".stdout")).write_bytes(stdout);(out/(prefix+".stderr")).write_bytes(stderr)
    (out/"accepted.json").write_bytes(archive.read("accepted.json"))
    if system=="ubuntu-24.04-arm":
        receipt=json.loads(archive.read("research/receipt.json"))
        assert receipt["tree"]==binding["selected_tree"] and set(receipt["readers"])=={"75","76"}
        (out/"research").mkdir()
        for name in archive.namelist():
            member=Path(name)
            if member.parent==Path("research") and not name.endswith("/"):
                (out/member).write_bytes(archive.read(name))
(out/"previous-evidence.json").write_text(json.dumps(dict(source=source["run"],artifact=asset,platform=system)))
assert git("rev-parse","HEAD^{tree}")==binding["selected_tree"] and not git("status","--porcelain")
