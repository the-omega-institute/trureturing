from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,platform,re,runpy,subprocess
host=Path.cwd().resolve()
fixture=Path(__file__).resolve().parent
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
source=fixture/"worktree-116"
public=json.loads((source/"public-jobs.json").read_bytes())
binding=json.loads((fixture/"research-binding.json").read_bytes())
system="macos-26" if platform.system()=="Darwin" else "ubuntu-24.04-arm"
expected=json.loads((source/"control-originals.json").read_bytes())[system]
pin=host/"Meta/research-worktree/mise.toml"
assert pin.read_bytes()==(source/"current.toml").read_bytes()
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==binding["selected_tree"]
assert not any((host/f).exists() for f in ("tools","Meta/tools-release.json","build/tools-releases"))
def scripts(dir):
    path=Path(dir)
    assert path in (source/"scripts"/"original",source/"scripts"/"selected")
    return {leaf:(path/leaf).read_bytes() for leaf in public["originals"]}
namespace=runpy.run_path(str(source/"measure.py"))
check=namespace["check"]
check.__globals__["load"]=scripts
result=out/"research-membership.json"
check(source/"scripts/original",source/"scripts/selected",pin,source/"previous.toml",result)
data=json.loads(result.read_bytes())
def normalize(collection):
    return {k:[code,re.sub(r"free-gi=\d+","free-gi=<measured>",stdout),stderr] for k,(code,stdout,stderr) in collection.items()}
for key in ("cases","original"):
    assert normalize(expected[key])==normalize(data[key])
for key in ("binary","rollback_binary","rollback_exit","restored","original_sources","installed_sources"):
    assert expected[key]==data[key]
with TemporaryDirectory() as tmp:
    root=Path(tmp)
    foreign=root/"foreign checkout";linked=root/"linked checkout"
    subprocess.run(["git","init","-q",foreign],check=True)
    subprocess.run(["git","worktree","add","--no-checkout","--detach",linked,"HEAD"],check=True)
    try:
        args=["mise","--quiet","-C",str(pin.parent),"exec","http:chrono-worktree","--","chrono-worktree","require-common-dir","--anchor",str(host),"--path"]
        facts={}
        for label,path,code in (("selected",host,0),("linked",linked,0),("foreign",foreign,1)):
            p=subprocess.run([*args,path],cwd=host,capture_output=True)
            assert p.returncode==code,(label,p.returncode,p.stderr)
            row=json.loads(p.stdout)
            assert (row["common_dir"]==row["expected_common_dir"])==(code==0)
            facts[label]=dict(exit=code,same=row["common_dir"]==row["expected_common_dir"])
        assert not (foreign/".lake").exists()
        (out/"research-worktree-selected.json").write_text(json.dumps(dict(tree=binding["selected_tree"],entries=facts)))
    finally:
        subprocess.run(["git","worktree","remove","--force",linked],check=True)
