"""Exercise both compatible compiler pins and the historical rejection of the new one."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess

fx=Path(__file__).resolve().parent
spec=json.loads((fx/"registration.json").read_bytes())
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
guard=Path("Meta/filemap-producer/mise.toml")
compiler=Path("Meta/actions-shard-identity/mise.toml")
platform_key={"Darwin":"macos-arm64","Linux":"linux-arm64"}[platform.system()]
old_guard=(fx/"prior-guard.toml").read_bytes()
old_compiler=(fx/"prior-compiler.toml").read_bytes()
new_guard,new_compiler=guard.read_bytes(),compiler.read_bytes()
assert new_guard!=old_guard and old_compiler!=new_compiler
states=[("old-checker-new-compiler",old_guard,new_compiler),
        ("old-checker-old-compiler",old_guard,old_compiler),
        ("new-checker-old-compiler",new_guard,old_compiler),
        ("restored",new_guard,new_compiler)]
checks={}
env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(Path.cwd()),"PYTHONDONTWRITEBYTECODE":"1"}
try:
    for name,g,c in states:
        guard.write_bytes(g)
        compiler.write_bytes(c)
        # FILEMAP enumerates the committed checker and runtime, so each control is a clean Git snapshot.
        subprocess.run(["git","add","--",guard,compiler],check=True)
        subprocess.run(["git","-c","user.name=Qualification","-c","user.email=qualification@localhost",
                        "commit","-qm","Select "+name],check=True)
        results={}
        for route,args in (("direct",["filemap-conform"]),("registered",["ci-unit","UNIT=filemap"])):
            run=subprocess.run(["make",*args],env=env,capture_output=True)
            raw=run.stdout+b"\n"+run.stderr
            (out/("checker-"+name+"-"+route+".log")).write_bytes(raw)
            rows=sorted(l.decode() for l in raw.splitlines() if l.startswith(b"FILEMAP-"))
            assert run.returncode==2
            refused=name=="old-checker-new-compiler"
            if refused:
                message=f"Meta/actions-shard-identity/mise.toml: expected the issued {platform_key} compiler cache".encode()
                assert message in raw and not rows,raw[-2500:]
            else:
                assert rows==spec["states"]["selected"]["diagnostics"],raw[-2500:]
            results[route]=dict(exit=run.returncode,rows=len(rows),log=sha256(raw).hexdigest())
        checks[name]=results
finally:
    subprocess.run(["git","checkout","-q","--detach",spec["commits"]["selected"]["oid"]],check=True)
assert not subprocess.check_output(["git","status","--porcelain"]) and guard.read_bytes()==new_guard and compiler.read_bytes()==new_compiler
(out/"checker-controls.json").write_text(json.dumps(dict(tree=spec["selected_tree"],release=spec["checker_release"],checks=checks),indent=2)+"\n")
