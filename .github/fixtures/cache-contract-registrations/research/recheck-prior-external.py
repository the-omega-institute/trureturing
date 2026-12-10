import shutil
from hashlib import sha256
probe=json.loads((fixture/'prior-art-census.json').read_bytes())
import tempfile
with tempfile.TemporaryDirectory() as tmp:
    hist=Path(tmp)/"historical"
    git("init","-q",str(hist))
    git("-C",str(hist),"remote","add","origin","https://github.com/the-omega-institute/trureturing.git")
    git("-C",str(hist),"config","remote.origin.promisor","true")
    git("-C",str(hist),"config","remote.origin.partialclonefilter","blob:none")
    git("-C",str(hist),"fetch","--quiet","--depth=1","--filter=blob:none","--no-tags","origin",probe["probe"]["historical"])
    git("-C",str(hist),"update-ref","HEAD",probe["probe"]["historical"])
    git("-C",str(hist),"checkout","HEAD","--","tools/scripts/agent/oeis-prior-art.py")
    controls=Path(tmp)/"controls"
    shutil.copytree(fixture/"probe",controls)
    binding=probe["probe"]|{"head":git("rev-parse","HEAD")}
    (controls/"binding.json").write_text(json.dumps(binding))
    assert not (host/"Meta/tools-release.json").exists()
    subprocess.run(["python3","-B",str(controls/"qualify.py"),str(host),str(hist),str(controls),str(out/"selected-prior-art")],env=env,check=True)
