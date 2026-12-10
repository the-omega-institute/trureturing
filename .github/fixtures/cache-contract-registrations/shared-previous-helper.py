inputs={'consumers':full['support']['inputs']['consumers'],'assets':{'ubuntu-24.04-arm': {'digest': '503059e2802ad7feb3d4af7077157e384d6bc4d8e6117dafd9d414e9837989a6'}, 'macos-26': {'digest': '503059e2802ad7feb3d4af7077157e384d6bc4d8e6117dafd9d414e9837989a6'}}}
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
