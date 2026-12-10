import shutil
from hashlib import sha256
search=json.loads((fixture/'repository-prior-art-census.json').read_bytes())
import tempfile
with tempfile.TemporaryDirectory() as tmp:
    controls=Path(tmp)/"controls"
    shutil.copytree(fixture/"repository-probe",controls)
    binding=search["probe"]|{"head":git("rev-parse","HEAD")}
    (controls/"binding.json").write_text(json.dumps(binding))
    assert not (host/"Meta/tools-release.json").exists()
    subprocess.run(["python3","-B",str(controls/"qualify.py"),str(host),str(controls),str(out/"selected-repository-prior-art")],env=env,check=True)
