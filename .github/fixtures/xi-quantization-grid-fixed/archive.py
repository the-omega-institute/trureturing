"""Compare every issued classification row with the archived actual-xi experiment."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryFile
import json
import subprocess
import sys

source, report_file, executable = [Path(arg).resolve() for arg in sys.argv[1:]]
sys.path.insert(0, str(source))
import xi_quantization as original

def compare(intervals, first, last):
    encoded = json.dumps(intervals).encode()
    with TemporaryFile() as captured:
        result = subprocess.run([executable,'--first',str(first),'--last',str(last)],
                                input=encoded,stdout=captured,stderr=subprocess.PIPE)
        assert result.returncode == 0 and not result.stderr, result.stderr
        captured.seek(0)
        digest = sha256()
        counts = {'entrywise':Counter({c:0 for c in original.CLASSES}), 'schur':Counter({c:0 for c in original.CLASSES})}
        missing = 0
        for m in range(first,last+1):
            bins = [original.certified_bin(intervals[name],m) for name in original.COORDINATES]
            row = captured.readline()
            if None in bins:
                assert row == f'{m},unresolved\n'.encode()
                missing += 1
                continue
            kx,ky,kb = bins
            direct = original.entrywise_class(m,kx,ky)
            schur = original.schur_class(m,kx,kb)
            assert row == original.stream_row(m,kx,ky,kb,direct,schur), m
            digest.update(row)
            counts['entrywise'][direct] += 1
            counts['schur'][schur] += 1
        assert not captured.read(1)
        return digest.hexdigest(),counts,missing

archived = report_file.read_bytes()
assert sha256(archived).hexdigest() == 'cf8220d31dd7f878e0381b50527198868669ad9e485bdead5618597662817806'
report = json.loads(archived.decode().split('```json\n')[1].split('\n```')[0])
digest, counts, missing = compare(report['rational_intervals_a_b_d'], *report['coverage']['requested_interval'])
assert missing == 0 and digest == report['classification_sha256'] and counts == report['exact_counts']
for m in (200, 1_400_000):
    assert compare(report['rational_intervals_a_b_d'],m,m)[2] == 0
ties = {'x':[-1,-1,2],'y':[1,1,2],'beta':[-1,-1,1]}
assert compare(ties,1,8)[2] == 0
assert compare(ties|{'x':[49,50,100]},1,1)[2] == 1
for bad,first,last in [(ties,0,1),(ties,3,2),(ties,1,1_400_001),
                       (ties|{'x':[1,0,10]},1,1),(ties|{'y':[0,0,0]},1,1),
                       (ties|{'beta':[0,2,1]},1,1),(ties|{'x':[0.25,0.5,1]},1,1)]:
    result = subprocess.run([executable,'--first',str(first),'--last',str(last)],input=json.dumps(bad).encode(),capture_output=True)
    assert result.returncode == 2 and not result.stdout and b'xi grid error' in result.stderr
print(json.dumps(dict(rows=1_399_999,sha256=digest,counts=counts,ambiguous=1,controls=[200,1_400_000]),sort_keys=True))
