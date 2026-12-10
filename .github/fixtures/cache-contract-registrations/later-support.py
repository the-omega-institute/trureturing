release_files={'trureturing-admission-linux-x86_64.tar.gz': '1f996c0773dfc12dcf8d91f3857967cace02d3f0ea0841a9a454b23c138d02b0', 'trureturing-admission-linux-aarch64.tar.gz': '381cc22153bfd1908edd023ebef7fbb2bf7451f03aa60848685622b6369bf0c8', 'trureturing-admission-macos-aarch64.tar.gz': '0b96bbc1b0ab787fc8f9d812a8c7c08586209057bfb5d9c6e4f428532f589652'}
release_asset_ids={'trureturing-admission-linux-aarch64.tar.gz': 861997152, 'trureturing-admission-linux-x86_64.tar.gz': 861997146, 'trureturing-admission-macos-aarch64.tar.gz': 861997154}
from hashlib import sha256
import io,tarfile
system={"Darwin":"macos-26","Linux":"ubuntu-24.04-arm"}[platform.system()]
suffix={"macos-26":"macos","ubuntu-24.04-arm":"linux"}[system]+"-aarch64.tar.gz"
archive,=[k for k in release_files if k.endswith(suffix)]
package=subprocess.check_output(["gh","api","--allow-escape-sequences","-H","Accept: application/octet-stream","repos/the-omega-institute/trureturing-harness-ci/releases/assets/"+str(release_asset_ids[archive])])
assert sha256(package).hexdigest()==release_files[archive]
with tarfile.open(fileobj=io.BytesIO(package),mode="r:gz") as tar:
    matches=[r for r in tar if r.isfile() and r.name.removeprefix("./").endswith("project-tests/assemblies/StrataLint.ScriptProcessTestSupport.dll")]
    original,=matches
    expected_helper=sha256(tar.extractfile(original).read()).hexdigest()
inputs={"consumers":full["support"]["inputs"]["consumers"],"assets":{system:{"digest":expected_helper}}}
installations=set()
dependency="StrataLint.ScriptProcessTestSupport"
for project in inputs["consumers"]:
    owner="StrataLint."+project+".Tests"
    trx, = (out/("selected-"+project+"-filtered")).glob("invocation.*/*.trx")
    case, = ElementTree.parse(trx).findall(".//{*}TestMethod")
    dll=Path(case.attrib["codeBase"]).resolve(strict=True)
    installations.add(dll.parent)
    deps=json.loads(dll.with_suffix(".deps.json").read_bytes())
    target=deps["targets"][deps["runtimeTarget"]["name"]]
    own, = [v for k,v in target.items() if k.startswith(owner+"/")]
    version=own["dependencies"][dependency]
    assert dependency+".dll" in target[dependency+"/"+version]["runtime"]
install, = installations
helper=install/(dependency+".dll")
digest=sha256(helper.read_bytes()).hexdigest()
assert digest==inputs["assets"][system]["digest"]
saved=helper.with_suffix(".withdrawn")
assert not saved.exists()
project="StrataLint.HeaderScript.Tests"
selected = batch["projects"]["HeaderScript"]["filtered"]["tests"]
key, = selected
argv=["make","test-project",f"TEST_PROJECT=tools/tests/{project}/{project}.csproj","TEST_FILTER=FullyQualifiedName="+selected[key][0]]
def invoke(phase):
    folder = out/phase
    folder.mkdir()
    run=subprocess.run(argv,cwd=host,env=env|{"TEST_RESULTS_DIRECTORY":str(folder)},capture_output=True,timeout=240)
    (folder/"stdout").write_bytes(run.stdout)
    (folder/"stderr").write_bytes(run.stderr)
    return run,list(folder.glob("invocation.*/*.trx"))
helper.rename(saved)
try:
    missing,files=invoke("withdraw-helper")
    assert missing.returncode != 0 and not helper.exists()
    detail = missing.stdout + missing.stderr + b"".join(file.read_bytes() for file in files)
    assert dependency.encode() in detail, detail[-2000:]
finally:
    saved.rename(helper)
restored,files=invoke("restore-helper")
assert restored.returncode==0 and sha256(helper.read_bytes()).hexdigest()==digest
trx,=files
row,=ElementTree.parse(trx).findall(".//{*}UnitTestResult")
assert (row.attrib["testId"],row.attrib["testName"],row.attrib["outcome"])==(key,*selected[key])
(out/"support-result.json").write_text(json.dumps(dict(digest=digest,projects=sorted(inputs["consumers"]),
     missing_exit=missing.returncode,restored=1),indent=2))
