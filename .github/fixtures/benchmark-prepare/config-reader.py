"""Qualify the prepared configuration with the new reader and the previous physical release."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys


def measure_config_reader(host, controller, area, out, fixtures, env, system, machine):
    prepared = area / 'prepared-lake-config'
    names = sorted(p.relative_to(prepared).as_posix() for p in prepared.rglob('*') if p.is_file())
    assert any(n.endswith('.olean') for n in names) and any(n.endswith('.olean.trace') for n in names)
    digests = {n:hashlib.sha256((prepared/n).read_bytes()).hexdigest() for n in names}
    witness = out/'exported-config-digests.json'
    witness.write_text(json.dumps(digests,sort_keys=True))
    reader = """from pathlib import Path
import hashlib,json,sys
config=Path('tools/lean-inspector-reg/.lake/config')
spec=json.loads(Path(sys.argv[1]).read_bytes())
actual={p.relative_to(config).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in config.rglob('*') if p.is_file()}
assert actual==spec
print('prepared-lake-config verified',len(actual))
sys.exit(int(sys.argv[2]))
"""
    device = {('Darwin','arm64'):'macos-aarch64',('Linux','aarch64'):'linux-aarch64'}[(system,machine)]
    release = json.loads((fixtures/'reader-releases.json').read_bytes())
    current_profile=controller/'Meta/report-prepare'
    previous_profile=out/'previous-profile'
    previous_profile.mkdir()
    shutil.copy2(fixtures/'previous-reader.toml',previous_profile/'mise.toml')
    def resolve(profile,version):
        tool='http:trureturing-report-prepare'
        subprocess.run(['mise','-C',profile,'install',tool],env=env,cwd=host,check=True)
        binary=Path(subprocess.check_output(['mise','-C',profile,'which','trureturing-report-prepare','--tool',tool],cwd=host,env=env,text=True).strip())
        sha=hashlib.sha256(binary.read_bytes()).hexdigest()
        assert sha==release[version]['files']['trureturing-report-prepare-'+device]
        return binary,sha
    current,current_hash=resolve(current_profile,'current')
    previous,previous_hash=resolve(previous_profile,'previous')
    active=host/'tools/lean-inspector-reg/.lake/config'
    assert not (host/'tools').exists()
    active.mkdir(parents=True)
    marker=active/'before-reader'
    marker.write_bytes(b'previous configuration')
    before=marker.stat()
    records=[]
    try:
        for phase,binary,exit_code in [('present',current,0),('child-exit',current,23),('previous',previous,64),('restored',current,0)]:
            word=0 if phase=='previous' else exit_code
            cmd=[binary,'with-prepared-config','--area',area,'--',sys.executable,'-I','-c',reader,witness,str(word)]
            p=subprocess.run(cmd,cwd=host,env=env,capture_output=True)
            assert p.returncode==exit_code,(phase,p.returncode,p.stderr)
            if phase=='previous':
                assert b'usage: trureturing-report-prepare' in p.stderr and b'prepared-lake-config verified' not in p.stdout
            else:
                assert b'prepared-lake-config verified' in p.stdout
            assert [p.name for p in active.iterdir()]==['before-reader']
            after=marker.stat()
            assert (before.st_ino,before.st_mtime_ns)==(after.st_ino,after.st_mtime_ns) and marker.read_bytes()==b'previous configuration'
            assert not (active.parent/'.report-prepare-reader').exists()
            assert all(hashlib.sha256((prepared/n).read_bytes()).hexdigest()==d for n,d in digests.items())
            records.append(dict(phase=phase,exit_code=exit_code,stdout=p.stdout.decode(),stderr=p.stderr.decode()))
    finally:
        shutil.rmtree(host/'tools')
    result=dict(files=len(digests),digest=hashlib.sha256(witness.read_bytes()).hexdigest(),current=current_hash,previous=previous_hash,records=records)
    (out/'config-reader.json').write_text(json.dumps(result,indent=2)+'\n')
    return result
