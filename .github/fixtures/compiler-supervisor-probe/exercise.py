"""Replay a completed real Lake result while the true checkpoint Node runner owns TERM."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys

def alive(pid):
    status=subprocess.run(['ps','-p',str(pid),'-o','stat='],text=True,capture_output=True)
    return status.returncode==0 and not status.stdout.strip().startswith('Z')
def working(command,args):
    root=Path.cwd();evidence=Path(os.environ['SUPERVISOR_PROBE_EVIDENCE']);config=json.loads(Path(os.environ['SUPERVISOR_MODULE_FIXTURE']).read_bytes())
    def save(name,obj):(evidence/name).write_text(json.dumps(obj,indent=2)+'\n')
    if command=='before-save':
        facts=json.loads((evidence/'owned.json').read_bytes())
        audit={'worker_alive':alive(facts['worker']),'orphan_alive':alive(facts['orphan']),'scratch_present':Path(facts['scratch']).exists()}
        save('before-save.json',audit);assert not any(audit.values()),audit
        return
    raw=args[0:2]==['tools/scripts/worktree/lean_compile_layers.py','build']
    stage=os.environ['STAGE'];assert raw and args[2:4]==['--stage',stage] and '--target' in args
    save('original-child.json',{'argv':args,'scratch':os.environ['TMPDIR']})
    if os.environ['GITHUB_RUN_ATTEMPT']!='1':
        identical={path:hashlib.sha256((root/path).read_bytes()).hexdigest()==item['sha256'] for path,item in config['files'].items()}
        save('restored.json',identical);assert all(identical.values()),identical
        return
    scratch=Path(os.environ['TMPDIR']);assert scratch.is_dir() and scratch.name=='scratch'
    rx,tx=os.pipe()
    first=os.fork()
    if first==0:
        os.setsid()
        nested=os.fork()
        if nested:os._exit(0)
        os.close(rx)
        null=os.open(os.devnull,os.O_RDWR)
        for fd in (0,1,2):os.dup2(null,fd)
        os.write(tx,str(os.getpid()).encode()+b'\n');os.close(tx)
        signal.pause();os._exit(0)
    os.close(tx);os.waitpid(first,0)
    with os.fdopen(rx,'rb') as stream:orphan=int(stream.readline())
    assert alive(orphan)
    save('owned.json',dict(worker=os.getpid(),orphan=orphan,scratch=str(scratch)))
    # Lake publishes the successful trace after its contents and sidecars.
    for path,item in sorted(config['files'].items(),key=lambda e:e[0].endswith('.trace')):
        target=root/path;target.parent.mkdir(exist_ok=True,parents=True)
        data=base64.b64decode(item['bytes']);assert hashlib.sha256(data).hexdigest()==item['sha256']
        temporary=target.with_name(target.name+'.tmp');temporary.write_bytes(data);temporary.replace(target)
    signal.pause()

def orchestrate():
    control=Path(__file__).resolve().parent
    work=Path.cwd()
    evidence=Path(os.environ['RUNNER_TEMP'])/'probe-evidence';evidence.mkdir(exist_ok=True)
    cfg=json.loads((control/'config.json').read_bytes());variant=os.environ['PROBE_VARIANT']
    assert variant in ('native','compat')
    host_ref=cfg['native_retired' if variant=='native' else 'compat_retired']
    temp=Path(os.environ['RUNNER_TEMP']);host=temp/'selected-host'
    def run(*args,cwd):return subprocess.check_output([str(x) for x in args],cwd=cwd,text=True).strip()
    run('git','worktree','add','--detach','--no-checkout',host,host_ref,cwd=work)
    run('git','sparse-checkout','set','--no-cone','/.github/','/.config/','/Meta/','/lean-toolchain','/lake-manifest.json','/lakefile.toml','/Reg/lake-manifest.json','/Reg/lakefile.toml',cwd=host)
    run('git','checkout','--quiet','--detach',host_ref,cwd=host)
    # Reuse upstream neighboring import installation from the already qualified retired host.
    import runpy
    helper=runpy.run_path(str(control/'host-replay.py'))
    assert not (host/'Meta/tools-release.json').exists()
    sources=helper['fetch_to_host'](host)
    # The enclosing action has already prepared its Lake dependency root.
    (host/'.lake').mkdir(exist_ok=True)
    assert not (host/'.lake/build').exists()
    shim=evidence/'bin';shim.mkdir()
    (shim/'python3').write_text("""#!/bin/sh
if test "$1" = tools/scripts/worktree/lean_compile_layers.py && test "$2" = build; then
  exec "$SUPERVISOR_PROBE_PYTHON" "$SUPERVISOR_PROBE_DRIVER" worker "$@"
fi
exec "$SUPERVISOR_PROBE_PYTHON" "$@"
""");(shim/'python3').chmod(0o755)
    env=os.environ|{'PATH':str(shim)+os.pathsep+os.environ['PATH'],'SUPERVISOR_PROBE_PYTHON':sys.executable,'SUPERVISOR_PROBE_DRIVER':str(control/'exercise.py'),'SUPERVISOR_MODULE_FIXTURE':str(control/'module.json'),'SUPERVISOR_PROBE_EVIDENCE':str(evidence),'GITHUB_WORKSPACE':str(host),'MISE_TRUSTED_CONFIG_PATHS':str(host),'LEAN_LAYER_INTERRUPT_PROBE':'true','LEAN_LAYER_TARGETS':'D5.LayerFixtureFourth D5Checks.CompareLocalDecls'}
    proc=subprocess.run(['node','--require',control/'observe-save.cjs','.github/actions/lean-compile-checkpoint/bootstrap.mjs'],cwd=host,env=env,capture_output=True,timeout=260)
    raw=(proc.stdout+proc.stderr).decode(errors='replace')
    body='\n'.join(line for line in raw.splitlines() if not line.startswith(('::debug::','::add-mask::')) and 'sig=' not in line and 'sig%3d' not in line.lower())
    (evidence/'node.log').write_text(body)
    if env['GITHUB_RUN_ATTEMPT']=='1':
        match=re.search(r'LEAN_LAYER_PROGRESS saved=(\d+) bytes=(\d+) stage=(\S+) cut=true groups=(\d+)',body)
        assert proc.returncode==1 and 'Controlled compiler interruption persisted.' in body and match and int(match[4])==1,body[-3000:]
        assert json.loads((evidence/'before-save.json').read_bytes())=={'worker_alive':False,'orphan_alive':False,'scratch_present':False}
        result={'artifact':int(match[1]),'bytes':int(match[2]),'groups':int(match[4]),'before_save':json.loads((evidence/'before-save.json').read_bytes())}
    else:
        match=re.search(r'LEAN_LAYER_PROGRESS restoring=(\d+) bytes=(\d+) stage=(\S+)',body)
        assert proc.returncode==0 and match and (evidence/'restored.json').is_file(),body[-3500:]
        result={'artifact':int(match[1]),'restored':json.loads((evidence/'restored.json').read_bytes())}
    files=json.loads((control/'module.json').read_bytes())
    result.update(variant=variant,host=host_ref,stage=env['STAGE'],os=env['RUNNER_OS'],attempt=env['GITHUB_RUN_ATTEMPT'],native=cfg['source'],previous=cfg['prior'],real_module=files['origin'],original_trace=files['original_trace_sha256'],source=sources,child=json.loads((evidence/'original-child.json').read_bytes()))
    result['mode']='same-job'
    (evidence/'probe.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
if __name__=='__main__':
    if sys.argv[1:] and sys.argv[1] in ('worker','before-save'):working(sys.argv[1],sys.argv[2:])
    else:orchestrate()
