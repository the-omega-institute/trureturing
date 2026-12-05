"""Download only the two staged index blobs named by the replay fixture."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

config = json.loads(Path(sys.argv[1]).read_bytes())
target = Path(sys.argv[2])
target.mkdir(parents=True, exist_ok=True)
for name, identity in config['indexes'].items():
    path = target / f'{name}-index.json'
    if not path.is_file():
        pending = path.with_suffix('.tmp')
        subprocess.run(['curl', '-fsSL', identity['url'], '-o', pending], check=True)
        with pending.open('rb') as asset:
            assert hashlib.file_digest(asset, 'sha256').hexdigest() == identity['sha256']
        pending.replace(path)
    with path.open('rb') as asset:
        assert hashlib.file_digest(asset, 'sha256').hexdigest() == identity['sha256']
