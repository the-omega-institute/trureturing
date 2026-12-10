from hashlib import sha256
from pathlib import Path
import json
import os
import runpy
import subprocess

fixture=Path(__file__).resolve().parent
host=Path.cwd()
expected=json.loads((fixture/"inspector-registration.json").read_bytes())
original=expected["judge"]
revision,tree=subprocess.check_output(["git","rev-parse","HEAD","HEAD^{tree}"],text=True).splitlines()
assert tree==expected["selected_tree"]
reference=original["reference"] | dict(retired=revision,tree=tree,base=expected["ordinary_base"],inputs=expected["judge_inputs"])
script=fixture/"inspector-cold-judge.py"
assert sha256(script.read_bytes()).hexdigest()==original["verifier_sha256"]
output=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"/"judge"
check=runpy.run_path(str(script))
os.environ["COMPILED_JUDGE_DEPENDENCIES"]=str(host/".lake/packages")
check["qualify_checkout"](host,output,reference)
(output/"reference.json").write_text(json.dumps(reference,indent=2))
