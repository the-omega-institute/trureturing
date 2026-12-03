"""The fixture stores Release metadata and downloaded bytes locally; the command runs offline."""
import atexit
import json
import os
from pathlib import Path
import sys

if os.environ.get('REPORT_REPLAY_CASE') and sys.argv[0].endswith('lean_module_cache.py'):
    import lean_module_remote as transport
    from test_lean_module_remote import Service

    case = os.environ['REPORT_REPLAY_CASE']
    fixture = Path(os.environ['REPORT_REPLAY_FILE']).read_bytes()
    index = json.loads(fixture)
    digest = '269142c2989d66e36c3d7beda9b236e69f8013bc2c58a6b6259e198b92e15886'
    service = Service()
    for row in index['shards'].values():
        release = service.releases.setdefault(row['version'], dict(id=len(service.releases)+1,
            tag_name=row['version'], draft=False, prerelease=False, assets=[]))
        release['assets'].append(dict(name=row['asset'], state='uploaded', size=row['bytes'],
                                      digest='sha256:' + row['sha256']))
    if case == 'reuse':
        release = service.releases[index['version']]
        release['assets'].append(dict(name=transport.CANDIDATE, state='uploaded', size=len(fixture),
                                      id=999999, digest='sha256:' + digest))
        service.files[index['version'], transport.CANDIDATE] = fixture

    read_asset = service.asset
    def read(asset, tag, *args):
        if asset['name'] == transport.CANDIDATE and case in ('truncated','altered'):
            service.reads.append((asset['name'], 0, None))
            yield fixture[:-1] + (b'!' if case=='altered' else b'')
        else:
            yield from read_asset(asset, tag, *args)
    service.asset = read
    writes = []
    def cache(operation, key, expected, path):
        if operation=='get':
            return False
        assert operation=='put' and expected==digest and path.read_bytes()==fixture
        writes.append(key)
        return True
    init = transport.Remote.__init__
    def init_remote(self, *args, **kwargs):
        init(self,*args,**kwargs)
        self.http = service
        self.actions = cache
    transport.Remote.__init__ = init_remote

    @atexit.register
    def save_observations():
        Path(os.environ['REPORT_REPLAY_IO']).write_text(json.dumps(dict(uploads=service.uploads,
                    read_assets=service.reads, cache_writes=writes)))
