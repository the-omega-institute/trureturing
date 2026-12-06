import hashlib, os
from pathlib import Path
root=Path(os.environ['GITHUB_WORKSPACE'])
writer=root/'controller'/'.github/fixtures/benchmark-reference/physical.py'
source=writer.read_bytes()
assert hashlib.sha256(source).hexdigest()=='020bb3396cd5c500eef469411ec3548f3825bad451ef98bf2fd6b2c15f7f9064'
os.environ['GITHUB_SHA']='3fb3a5f7cdae5f431a7cbf4f0a121286f49d1675'
program=source.decode().replace("step('Prepare shared compiler inputs and time the candidate report additions')","# Fetch pinned external Mathlib objects before measuring the report program.\nmathlib, = [p for p in json.loads((host/'lake-manifest.json').read_bytes())['packages'] if p['name']=='mathlib']\nassert mathlib['rev']=='56a005855ea17e0b0958f73ec801ae140b0a1679'\nmathlib_dir=host/'.lake/packages/mathlib'\n# Resolve only the pinned Lake package checkout and cache executable.\ncall('lake','exe','cache','get','Mathlib')\nassert call('git','rev-parse','HEAD',cwd=mathlib_dir)==mathlib['rev']\nmathlib_root=mathlib_dir/'.lake/build/lib/lean/Mathlib'\nassert (mathlib_root/'Init.olean').is_file()\nassert not (host/'.lake/build/lean-inspector/producer/bin/reportWorkspace').exists()\n(out/'prerequisite.json').write_text(json.dumps(dict(package='mathlib',revision=mathlib['rev'],\n    cache_command=['lake','exe','cache','get','Mathlib'],report_workspace_before=False)))\n\nstep('Prepare shared compiler inputs and time the candidate report additions')")
exec(compile(program,str(writer),'exec'),{'__file__':str(writer)})
