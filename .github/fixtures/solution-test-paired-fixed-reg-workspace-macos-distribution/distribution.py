"""Capture and equalize the candidate-pinned macOS Distribution binary before either full run."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import tomllib

def prepare(root, out):
    assert (platform.system(), platform.machine()) == ('Darwin', 'arm64')
    config = root / '.config/mise/conf.d'
    manifest = config / 'distribution.toml'
    raw = manifest.read_bytes()
    entry = tomllib.loads(raw.decode())['tools']['http:chrono-distribution']
    env = os.environ | {'MISE_OVERRIDE_CONFIG_FILENAMES': manifest.name,
                        'MISE_CEILING_PATHS': str(config.parent)}
    mise = ['mise', '-C', str(config)]
    subprocess.run([*mise, 'install', 'http:chrono-distribution'], env=env, check=True)
    binary = Path(subprocess.check_output([*mise, 'exec', 'http:chrono-distribution', '--',
                                          '/usr/bin/which', entry['bin']], env=env, text=True).strip())
    with binary.open('rb') as stream:
        digest = 'sha256:' + hashlib.file_digest(stream, 'sha256').hexdigest()
    assert digest == entry['platforms']['macos-arm64']['checksum']
    temporary = Path(os.environ['RUNNER_TEMP']) / 'solution-qualification-checkouts'
    temporary.mkdir(exist_ok=True)
    os.environ['TMPDIR'] = str(temporary)
    receipt = {'manifest': hashlib.sha256(raw).hexdigest(), 'version': entry['version'],
               'binary': str(binary), 'checksum': digest, 'temp': str(temporary)}
    (out / 'observed-distribution.json').write_text(json.dumps(receipt, indent=2) + '\n')
