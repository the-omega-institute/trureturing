"""Run the real public-production Make target against process-isolated Release storage."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
import fcntl
import json
import os
import subprocess
import sys

host, makefile, output = map(lambda s: Path(s).resolve(), sys.argv[1:4])
arm = sys.argv[4]
output.mkdir(parents=True, exist_ok=True)
def dump(p, obj):
    p.write_text(json.dumps(obj, ensure_ascii=True, indent=2) + "\n")
bin_dir = output / 'commands'
bin_dir.mkdir(exist_ok=True)
gh = bin_dir / 'gh'
gh.write_text('#!/bin/sh\nprintf "%s\\n" "$*" >> "$PREFLIGHT_GH_LOG"\nexit 91\n')
gh.chmod(0o755)
(bin_dir/'python3').symlink_to(sys.executable)
valid = {"name":"mathlib","rev":"3"*40}
cases = {
    "default": {}, "publish-only": {}, "missing-full": {}, "env-full": {}, "indexed": {},
    "explicit-ref": {}, "explicit-commit": {}, "mixed-case": {}, "no-reg": {},
    "reg-only": {}, "bad-source-busy-lock": {}, "no-mathlib": {"packages":[]},
    "duplicate": {"packages":[valid,valid]}, "foreign": {"packages":[{},valid,{"rev":32,"name":None}]},
    "non-object": {"packages":[[],valid]}, "upper": {"packages":[{"name":"mathlib","rev":"D"*40}]},
    "all-zero": {"packages":[{"name":"mathlib","rev":"0"*40}]}, "manifest-missing": {},
    "bad-json": {}, "invalid-utf8": {}, "missing-packages": {}, "top-sequence": {},
    "symlink-build": {}, "symlink-cache": {}, "symlink-lock": {}, "busy-lock": {},
    "file-build": {}, "file-cache": {}, "directory-lock": {}, "directory-manifest": {},
    "shared-lock": {}, "reg-symlink": {}, "parent-run": {}, "observer-failure": {},
    "leading-dash-source": {}, "nan-foreign": {}, "duplicate-json-key": {},
    "foreign-surrogate": {}, "bom": {}, "null-revision": {"packages":[{"name":"mathlib","rev":None}]},
}
def run_case(name):
    with ExitStack() as holds:
        path = output / name
        path.mkdir()
        checkout = path / 'source'
        checkout.mkdir()
        meta = checkout / 'Meta'
        meta.mkdir()
        registered = meta / 'tools-release.json'
        registered.write_text('{}')
        config = checkout / '.config/mise/conf.d'
        config.mkdir(parents=True)
        if name in ('no-reg','reg-only','reg-symlink'):
            registered.unlink()
        if name == 'reg-only':
            (config/'reg-workspace.toml').touch()
        if name == 'reg-symlink':
            (meta/'target').touch()
            registered.symlink_to(meta/'target')
        manifest = checkout / 'lake-manifest.json'
        manifest.write_text(json.dumps(cases[name] or {"packages":[valid]}))
        if name == 'bad-json': manifest.write_text('{\n  "packages": [}')
        if name == 'invalid-utf8': manifest.write_bytes(b'{\xff}')
        if name == 'bom': manifest.write_bytes(b'\xef\xbb\xbf' + manifest.read_bytes())
        if name == 'nan-foreign': manifest.write_text(json.dumps({"packages":[valid,{"v":float('nan')}]}))
        if name == 'duplicate-json-key':
            manifest.write_text('{"packages":false,"packages":[' + json.dumps(valid) + ']}')
        if name == 'foreign-surrogate':
            manifest.write_text(json.dumps({"packages":[valid,{"name":"\udc90"}]}, ensure_ascii=True))
        if name == 'manifest-missing': manifest.unlink()
        if name == 'directory-manifest': manifest.unlink(); manifest.mkdir()
        if name == 'missing-packages': manifest.write_text('{}')
        if name == 'top-sequence': manifest.write_text('[]')
        build = checkout/'build'
        cache = build/'tools-releases'
        lock = cache/'install.lock'
        if name == 'symlink-build': build.symlink_to(path/'missing', target_is_directory=True)
        if name == 'file-build': build.touch()
        if name == 'file-cache': build.mkdir(); cache.touch()
        if name == 'symlink-cache': build.mkdir(); cache.symlink_to(path/'missing', target_is_directory=True)
        if name == 'symlink-lock': cache.mkdir(parents=True); lock.symlink_to(path/'missing')
        if name == 'directory-lock': cache.mkdir(parents=True); lock.mkdir()
        if name in ('bad-source-busy-lock','busy-lock','shared-lock'):
            cache.mkdir(parents=True)
            stream = holds.enter_context(lock.open('a'))
            fcntl.flock(stream, fcntl.LOCK_SH if name=='shared-lock' else fcntl.LOCK_EX)
        logs = path/'journal'
        if name == 'observer-failure': logs.touch()
        else: logs.mkdir()
        env = dict(os.environ)
        for k in tuple(env):
            if k.startswith(('LEAN_CACHE_', 'TRURETURING_MAINTENANCE_')) or k in ('STRATALINT_CACHE_REPO','FULL_BUILD'):
                del env[k]
        env.update(PATH=str(bin_dir)+os.pathsep+env['PATH'], PREFLIGHT_GH_LOG=str(path/'gh.log'),
                   GH_TOKEN='',GITHUB_TOKEN='',TRURETURING_MAINTENANCE_LOG_DIR=str(logs),
                   PYTHONDONTWRITEBYTECODE='1')
        if name == 'mixed-case': env['STRATALINT_CACHE_REPO']='The-Omega-Institute/TRURETURING'
        if name == 'parent-run': env['TRURETURING_MAINTENANCE_RUN_ID']='original-parent'
        if name == 'observer-failure': env['TRURETURING_MAINTENANCE_LOG_DIAGNOSTICS']='1'
        cmd = ['make','--no-print-directory','-f',str(makefile),'SHELL=/bin/bash -x','lean-cache-to-github-without-mathlib','LEAN_CACHE_REPOSITORY='+str(checkout)]
        if arm == 'rollback': cmd.append('LEAN_CACHE_PUBLISHER=bundle')
        if name == 'publish-only': cmd += ['LEAN_CACHE_PUBLISH_ONLY=1']
        elif name == 'env-full': env['FULL_BUILD']='1'
        elif name != 'missing-full': cmd += ['FULL_BUILD=1']
        if name == 'indexed': cmd += ['LEAN_CACHE_INDEXED=1']
        if name in ('explicit-ref','bad-source-busy-lock'): cmd += ['LEAN_CACHE_SOURCE_REF=refs/heads/dev']
        if name == 'explicit-commit': cmd += ['LEAN_CACHE_SOURCE_COMMIT='+'a'*40]
        if name == 'leading-dash-source': cmd += ['LEAN_CACHE_SOURCE_REF=--unexpected']
        p = subprocess.run(cmd, cwd=host,env=env, capture_output=True,text=True)
        (path/'stdout').write_text(p.stdout); (path/'stderr').write_text(p.stderr)
        receipts = [json.loads(s.partition(' ')[2]) for s in p.stdout.splitlines() if s.startswith('LEAN_CACHE_PUBLISH ')]
        events = [json.loads(s) for f in logs.glob('*.jsonl') for s in f.read_text().splitlines()] if logs.is_dir() else []
        if events:
            assert len({e['run_id'] for e in events}) == 1
            assert len({e['pid'] for e in events}) == 1
            assert all(e['repository']==str(host) for e in events),(name,events)
            assert all(e['parent_run_id']==('original-parent' if name=='parent-run' else None) for e in events)
            assert all('time' in e and e['parent_pid'] for e in events)
        fields = [{k:v for k,v in e.items() if k not in ('time','duration_seconds','pid','parent_pid','run_id','repository')} for e in events]
        for r in receipts: r['reason']=r['reason'].replace(str(checkout),'$CHECKOUT')
        result = dict(name=name,exit=p.returncode,receipts=receipts,events=fields,
                      guard=(lock.exists() or lock.is_symlink()),gh_calls=(path/'gh.log').exists(),
                      diagnostics=[s for s in p.stderr.splitlines() if s.startswith('MAINTENANCE_LOG_WARNING ')])
        assert p.returncode==2 and not result['gh_calls'],(name,result,p.stderr[-400:])
        if name in ('leading-dash-source','missing-full'):
            assert not receipts,(name,result)
        else:
            assert len(receipts)==1 and receipts[0]['status']=='failed',(name,result,p.stderr[-400:])
            assert len(events)==(0 if name=='observer-failure' else 4),(name,result)
        if name=='observer-failure':
            assert result['diagnostics'],(name,result,p.stderr[-400:])
        dump(path/'result.json',result)
        return result
with ThreadPoolExecutor(3) as execution:
    rows = list(execution.map(run_case, cases))
dump(output/'result.json',rows)
print(arm,len(rows),flush=True)
