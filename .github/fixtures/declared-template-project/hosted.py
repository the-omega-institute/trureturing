"""Exercise a detached DeclaredTemplate build on the actual Tools #229 consumer."""
from pathlib import Path
from xml.etree import ElementTree
from collections import Counter
import hashlib, json, os, subprocess

host = Path.cwd()
scratch = Path(os.environ["RUNNER_TEMP"])
out = scratch / "declared-evidence"
out.mkdir(exist_ok=True)
read = lambda p: json.loads(p.read_bytes())
cases = read(scratch / "declared-fixture" / "cases.json")
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() == os.environ["DECLARED_HOST"]
pin = read(host / "Meta/tools-release.json")
assert pin["source_sha"] == "ae0a5e284599a346f13c5322746dcb4fe832145b"
(host / "Meta/tools-release.json").unlink()
subprocess.run(["git","-c","user.name=Qualification","-c","user.email=qualification@localhost",
                "commit","-qm","Withdraw the aggregate pin from the consumer","--","Meta/tools-release.json"],check=True)
assert not (host/"tools").exists() and not (host/"build/tools-releases").exists()
assembly = scratch/"declared-assemblies/StrataLint.DeclaredTemplate.Tests.dll"
assert assembly.is_file()
env = os.environ | {"TRURETURING_DECLARED_TEMPLATE_TEST_CHECKOUT":str(host)}
native = {i:r for i,r in cases.items() if "FourierBridgeSourceEvidenceTests." in r[0]}
assert len(native)==2
method,={r[0].split("(")[0] for r in native.values()}
negative={k:[v[0],"Failed"] for k,v in native.items()}
one={i:r for i,r in cases.items() if r[0].endswith(".reg_only_change_dispatches_declared_observation")}
assert len(one)==1
def trial(name, expected, status, expression=None, extra_env=None):
    dest=out/name; dest.mkdir()
    argv=["dotnet","vstest",str(assembly),"--ResultsDirectory:"+str(dest),"--Logger:trx;LogFileName=trial.trx"]
    if expression: argv.append("--TestCaseFilter:"+expression)
    with (dest/"stdout").open("wb") as so,(dest/"stderr").open("wb") as se:
        cp=subprocess.run(argv,env=env | (extra_env or {}),stdout=so,stderr=se)
    doc=ElementTree.parse(dest/"trial.trx")
    ids={x.attrib["id"]:Path(x.find("{*}TestMethod").attrib["codeBase"]) for x in doc.findall(".//{*}UnitTest")}
    rows={}
    for x in doc.findall(".//{*}UnitTestResult"):
        key=x.attrib["testId"]
        assert key not in rows and ids[key]==assembly
        rows[key]=[x.attrib["testName"],x.attrib["outcome"]]
    (dest/"result.json").write_text(json.dumps({"exit":cp.returncode,"rows":rows},indent=2))
    if (cp.returncode,rows)!=(status,expected):
        print(name,cp.returncode,Counter(v[1] for v in rows.values()),flush=True)
        for x in doc.findall(".//{*}UnitTestResult"):
            if x.attrib["outcome"]=="Failed":print(x.attrib["testName"],x.findtext(".//{*}Message"),(x.findtext(".//{*}StdOut") or "")[-3200:],flush=True)
        raise AssertionError(name)
trial("filtered",one,0,"FullyQualifiedName="+next(iter(one.values()))[0])
trial("missing-reports",negative,1,"FullyQualifiedName="+method,{"FOURIER_BRIDGE_SOURCE_ARTIFACTS":str(scratch/"absent-reports")})
trial("entire",cases,0)
modules=host/".lake/build/lean-inspector/modules"
names=["D5.S3.Fourier.IntegerCharacterCoercivity","D5.S3.TotalVariation.PrimitiveBridgeCancellation"]
archives={n:hashlib.sha256((modules/(n+".zip")).read_bytes()).hexdigest() for stem in names for n in (stem,"Reg."+stem)}
trial("restored",native,0,"FullyQualifiedName="+method,{"FOURIER_BRIDGE_SOURCE_ARTIFACTS":str(modules)})
assert not (host/"Meta/tools-release.json").exists() and not (host/"tools/tests/StrataLint.DeclaredTemplate.Tests").exists()
assert not list((host/"build/tools-releases").glob("*.tar.gz"))
(out/"verified.json").write_text(json.dumps(dict(host=os.environ["DECLARED_HOST"],managed=os.environ["DECLARED_SOURCE"],
    assembly=hashlib.sha256(assembly.read_bytes()).hexdigest(),native_archives=archives),indent=2)+"\n")
