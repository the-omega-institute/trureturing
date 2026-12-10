"""Follow both pre-freeze judgement-form references and compare the bytes at each reading route."""
from pathlib import Path
from urllib.parse import urlparse
import hashlib
import json
import platform
import re
import subprocess
import sys
import tarfile
import tempfile

TOOLS = "the-omega-institute/trureturing-tools"
SCRIBE = "the-omega-institute/trureturing-harness-scribe"
GUIDE = "skills/autonomous-research/SKILL.md"
ROOT = "tools/scripts/agent/openproblem/"
READERS = [ROOT + "README.md", ROOT + "TARGET-GATES.md"]
RELATIVE = "templates/judgement-form-check-template.md"
TEMPLATE = ROOT + RELATIVE

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")

def gh(repo, path, accept="application/vnd.github+json"):
    return subprocess.check_output(["gh", "api", "--allow-escape-sequences", "-H", "Accept: "+accept, "repos/"+repo+"/"+path])

def remote_file(ref, path):
    return gh(TOOLS, "contents/"+path+"?ref="+ref, "application/vnd.github.raw+json")

def store(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(data)
    return data

def checkout_guide(root, binding):
    row, = [line for line in (root/GUIDE).read_text().splitlines() if line.startswith("| External named open problem |")]
    target, = re.findall(r'\[the open-problem guide\]\((https://github\.com/the-omega-institute/trureturing-tools/blob/[0-9a-f]{40}/tools/scripts/agent/openproblem/README\.md)\)', row)
    assert target == binding["manual"]["url"]
    return target

def archive_inputs(work, binding):
    aggregate = binding["aggregate"]
    tag = json.loads(gh(TOOLS, "releases/tags/"+aggregate["version"]))
    asset, = [item for item in tag["assets"] if item["name"] == "trureturing-tools.tar.gz"]
    assert asset["digest"] == "sha256:"+aggregate["sha256"] and asset["id"] == binding["historical_asset_id"]
    wanted = set(READERS+[TEMPLATE])
    with subprocess.Popen(["gh","api","--allow-escape-sequences","-H","Accept: application/octet-stream","repos/"+TOOLS+"/releases/assets/"+str(asset["id"])], stdout=subprocess.PIPE) as child:
        digest = hashlib.sha256()
        class Reader:
            def read(self, size):
                data = child.stdout.read(size)
                digest.update(data)
                return data
        reader = Reader()
        seen = set()
        with tarfile.open(fileobj=reader,mode="r|gz") as archive:
            for member in archive:
                if member.name in wanted:
                    assert member.isfile() and member.name not in seen and member.size < 150000
                    store(work/member.name, archive.extractfile(member).read())
                    seen.add(member.name)
        while reader.read(65536):
            pass
        assert child.wait() == 0 and digest.hexdigest() == aggregate["sha256"] and seen == wanted

def old_target(reader, document):
    relative, = re.findall(r'`([^`]*judgement-form-check-template\.md)`', document.decode())
    assert relative == RELATIVE
    return str(Path(reader).parent/relative)

def exercise(out, work, binding, guide):
    release, manual = binding["release"], binding["manual"]
    expected = (work/TEMPLATE).read_bytes()
    assert (sha(expected),len(expected)) == (release["sha256"], release["size"])
    selected_ref = urlparse(guide).path.split("/blob/")[1].split("/",1)[0]
    assert selected_ref == manual["head"]
    assert gh(SCRIBE,"releases/assets/"+str(release["asset_id"]),"application/octet-stream") == expected
    for reader in READERS:
        name = Path(reader).name
        original = store(out/"historical"/name, (work/reader).read_bytes())
        assert (work/old_target(reader, original)).read_bytes() == expected
    old = work/TEMPLATE
    removed = work/"withdrawn-template"
    old.rename(removed)
    try:
        for phase, ref in [("selected", selected_ref), ("rollback", manual["base"]), ("restored", selected_ref)]:
            for reader in READERS:
                assert not old.exists()
                name = Path(reader).name
                document = store(out/phase/name, remote_file(ref, reader))
                if phase == "rollback":
                    form = remote_file(ref, old_target(reader, document))
                else:
                    url, = re.findall(r'\[[^\]]+\]\(([^)\s]*judgement-form-check-template\.md)\)', document.decode())
                    assert url == release["asset"]
                    form = subprocess.check_output(["curl","--silent","--show-error","--fail","--location",url])
                assert store(out/phase/(name+".form.md"),form) == expected
    finally:
        removed.rename(old)
    store(out/"historical"/"template.md", expected)

def verify_evidence(payload, out):
    expected = (out/"historical/template.md").read_bytes()
    assert sha(expected) == payload["selected"]["sha256"] and len(expected) == payload["selected"]["size"]
    for reader in READERS:
        name = Path(reader).name
        assert old_target(reader,(out/"historical"/name).read_bytes()) == TEMPLATE
        assert old_target(reader,(out/"rollback"/name).read_bytes()) == TEMPLATE
        for phase in ("selected","rollback","restored"):
            assert (out/phase/(name+".form.md")).read_bytes() == expected
        selected = (out/"selected"/name).read_bytes()
        assert selected == (out/"restored"/name).read_bytes()
        assert re.findall(r'\[[^\]]+\]\(([^)\s]*judgement-form-check-template\.md)\)',selected.decode()) == [payload["selected"]["asset"]]

def both_hosts(normal, joint, binding, out):
    with tempfile.TemporaryDirectory() as tmp:
        archive = Path(tmp)
        archive_inputs(archive,binding)
        for host, target, revision in [(normal,out,binding["normal"]), (joint,out/"joint",binding["joint"])]:
            actual = subprocess.check_output(["git","-C",host,"rev-parse","HEAD"],text=True).strip()
            assert actual == revision
            if host == normal:
                assert read(host/"Meta/tools-release.json") == binding["aggregate"]
            else:
                assert not (host/"Meta/tools-release.json").exists()
            guide = checkout_guide(host,binding)
            exercise(target,archive,binding,guide)
            payload = dict(revision=actual, inputs={GUIDE: sha((host/GUIDE).read_bytes())}, guide=guide,
                           selected={key:binding["release"][key] for key in ("sha256","size","asset","asset_id")},
                           historical_asset=binding["historical_asset_id"], system=platform.system(),arch=platform.machine())
            verify_evidence(payload,target)
            save(target/"result.json",payload)

if __name__ == "__main__":
    normal, joint, binding, out = map(Path,sys.argv[1:])
    both_hosts(normal,joint,read(binding),out)
