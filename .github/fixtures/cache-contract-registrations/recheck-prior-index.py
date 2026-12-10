import shutil
from hashlib import sha256
census=json.loads((fixture/'miner-census.json').read_bytes())
import tempfile
with tempfile.TemporaryDirectory() as tmp:
    historical=Path(tmp)/"historical"
    git("init","-q",str(historical))
    git("-C",str(historical),"fetch","--quiet","--depth=1","--no-tags","https://github.com/the-omega-institute/trureturing.git",census["miner"]["historical"])
    git("-C",str(historical),"update-ref","HEAD",census["miner"]["historical"])
    git("-C",str(historical),"checkout","HEAD","--","tools/scripts/agent/openproblem","Problems","D5","Library")
    controls=Path(tmp)/"controls"
    shutil.copytree(fixture/"miner",controls)
    binding=census["miner"]|{"head":git("rev-parse","HEAD"),"retired":True}
    (controls/"binding.json").write_text(json.dumps(binding))
    assert not (host/"Meta/tools-release.json").exists()
    subprocess.run(["python3","-B",str(controls/"qualify.py"),str(host),str(historical),str(controls),str(out/"selected-miner")],env=env,check=True)
    journals(host,out/"selected-index-journals",full["journals"])
    docs=full["journals"]
    for phase,commit in [("historical",docs["legacy"]),("selected",docs["head"]),("rollback",docs["base"]),("restored",docs["head"])]:
        document=subprocess.check_output(["gh","api","--allow-escape-sequences","-H","Accept: application/vnd.github.raw+json","repos/the-omega-institute/trureturing-tools/contents/tools/scripts/agent/openproblem/SCREENED-OUT.md?ref="+commit])
        assert sha256(document).hexdigest()==census["journal_sha256"] and b"SCREENED-OUT-R52.md" in document
        (out/("selected-index-"+phase+".md")).write_bytes(document)
