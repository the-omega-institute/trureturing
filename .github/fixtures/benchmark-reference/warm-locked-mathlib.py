import hashlib, os
from pathlib import Path
root=Path(os.environ['GITHUB_WORKSPACE'])
writer=root/'controller'/'.github/fixtures/benchmark-reference/physical.py'
source=writer.read_bytes()
assert hashlib.sha256(source).hexdigest()=='d970addde6e198f9f59610f9d9a9af3c8965aa0610ad7eaf111ce43352f5d950'
os.environ['GITHUB_SHA']='e7b50386f5269182d58623230c6b8d7641320750'
program=source.decode().replace("step('Prepare shared compiler inputs and time the candidate report additions')","# Fetch pinned external Mathlib objects before measuring the report program.\nmathlib, = [p for p in json.loads((host/'lake-manifest.json').read_bytes())['packages'] if p['name']=='mathlib']\nassert mathlib['rev']=='56a005855ea17e0b0958f73ec801ae140b0a1679'\nmathlib_dir=host/'.lake/packages/mathlib'\n# Resolve only the pinned Lake package checkout and cache executable.\ncall('lake','exe','cache','get','Mathlib')\nassert call('git','rev-parse','HEAD',cwd=mathlib_dir)==mathlib['rev']\nmathlib_root=mathlib_dir/'.lake/build/lib/lean/Mathlib'\nassert (mathlib_root/'Init.olean').is_file()\nassert not (host/'.lake/build/lean-inspector/producer/bin/reportWorkspace').exists()\n(out/'prerequisite.json').write_text(json.dumps(dict(package='mathlib',revision=mathlib['rev'],\n    cache_command=['lake','exe','cache','get','Mathlib'],report_workspace_before=False)))\n\nstep('Prepare shared compiler inputs and time the candidate report additions')")
exec(compile(program,str(writer),'exec'),{'__file__':str(writer)})
