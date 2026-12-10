from tempfile import TemporaryDirectory
from urllib.request import urlopen
from hashlib import sha256
import shutil,sys
with TemporaryDirectory() as directory:
    control = Path(directory)
    info = next_group["gap"] | {"host":git("rev-parse","HEAD")}
    (control/"binding.json").write_text(json.dumps(info))
    for code in ("scribe_gap.sh","installed.sh"):
        shutil.copyfile(fixture/("gap-"+code),control/code)
    target = out/"selected-cover"
    subprocess.run([sys.executable,"-B",fixture/"gap-measure.py",host.parent/"gap-historical",host,
                    host.parent/"gap-theories",control,target],check=True,env=env)
    evidence = json.loads((target/"accepted.json").read_bytes())
    assert evidence["original"]["historic"]["missing"] == 226
    frozen = ["D5/S3/Analytic/GoldenEulerBeta","D5/S3/ObserverMemory/PrimePowerTensorTower"]
    hashes = {}
    for module in frozen:
        path = "Golden/Frozen/state/"+module+".lean.json"
        with urlopen("https://raw.githubusercontent.com/the-omega-institute/trureturing/"+info["consumer_sha"]+"/"+path,timeout=60) as source:
            live = source.read()
        assert live == (host/path).read_bytes()
        hashes[path] = sha256(live).hexdigest()
    (target/"compared-frozen-shards.json").write_text(json.dumps(hashes,indent=2))
