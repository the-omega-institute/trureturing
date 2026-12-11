"""Rebuild the operator's original exact boxes and join their active slots to the retained node rows."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import base64
import io
import itertools
import json
import lzma
import runpy

import subprocess
import sys

dataset, executable, extension = [Path(value).resolve() for value in sys.argv[1:]]
import importlib.util
spec=importlib.util.spec_from_file_location('_trureturing_prime_slab_box',extension)
module=importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
meta=json.loads((dataset/'experiment.json').read_bytes())
cpu_script=dataset/'producer-sources/aeb0733a1e38239cdf54a0ef9e1e2e5e88eb195e74c0c63135748be4b1ce165f.py'
assert sha256(cpu_script.read_bytes()).hexdigest()==cpu_script.stem
source=runpy.run_path(str(cpu_script))
def digest(data):return sha256(data).hexdigest()
def replay(shard):
    q=shard['prime_support'][-1]
    encoded=(dataset/shard['path']).read_bytes()
    assert len(encoded)==shard['bytes'] and digest(encoded)==shard['sha256']
    assert encoded.count(b'\n')==1 and encoded.endswith(b'\n')
    packed=base64.b64decode(encoded[:-1],validate=True)
    assert base64.b64encode(packed)+b'\n'==encoded
    assert len(packed)==shard['decoded_xz_bytes'] and digest(packed)==shard['decoded_xz_sha256']
    del encoded
    kept={}
    count=Counter()
    exponents=set()
    output=sha256()
    scientific=sha256()
    cells=0
    size=0
    last={'boxes':0,'nodes':0}
    first_node=True
    # Compute the released boxes in small batches. The native stream accepts one triple per line.
    inputs=list(itertools.product(range(16),repeat=3))
    candidates={}
    for start in range(0,len(inputs),48):
        coordinates=[list(zip((2,3,q),power)) for power in inputs[start:start+48]]
        payload=b''.join(json.dumps(pairs).encode()+b'\n' for pairs in coordinates)
        native=subprocess.run([executable],input=payload,capture_output=True,check=True)
        assert not native.stderr
        lines=native.stdout.splitlines()
        assert len(lines)==len(coordinates)
        for pairs,line in zip(coordinates,lines,strict=True):
            got=json.loads(line)
            expected=source['make_box'](pairs)
            assert got==expected==json.loads(module.box_json(pairs)), pairs
            candidates[tuple(tuple(x) for x in pairs)]=digest(source['dumps'](got).encode())
    with lzma.LZMAFile(io.BytesIO(packed)) as stream:
        header=stream.readline()
        size+=len(header)
        output.update(header)
        layout=json.loads(header)
        assert layout['columns']==meta['representation']['columns'],layout.keys()
        for line in stream:
            size+=len(line)
            output.update(line)
            table,rowid,*values=json.loads(line)
            assert table in last and rowid>last[table]
            last[table]=rowid
            cells+=len(values)
            row=dict(zip(layout['columns'][table],values,strict=True))
            document=json.loads(row['document'])
            count[table]+=1
            if table=='boxes':
                assert first_node and row['complete']==1
                pairs=json.loads(row['id'])
                assert [p for p,b in pairs]==[2,3,q]
                powers=tuple(b for p,b in pairs)
                assert powers not in exponents and all(0<=v<=15 for v in powers)
                exponents.add(powers)
                box=source['make_box'](pairs)
                assert digest(source['dumps'](box).encode())==candidates.pop(tuple(tuple(x) for x in pairs))
                nodes=box.pop('nodes')
                assert source['dumps'](box)==row['document'] and box==document
                assert row['active']==sum(s['active'] for s in box['slots'])==len(nodes)
                assert row['pilot']==int(source['pilot_box'](pairs))
                scientific.update((source['dumps'](box)+'\n').encode())
                count['raw_slots']+=len(box['slots'])
                count['active_slots']+=len(nodes)
                for node in nodes:
                    key=node['key']
                    assert key not in kept
                    kept[key]=digest(source['dumps'](node).encode())
            else:
                first_node=False
                assert row['status']==document['status']=='completed' and row['sign']==document['sign']=='negative'
                node={'key':row['key'],'input':document['input'],'exact':document['exact'],'origin':document['origin']}
                assert digest(source['dumps'](node).encode())==kept.pop(row['key'])
                assert source['canonical_key'](node['input']['coordinates'],node['input']['exp_M0'],node['input']['exp_M1'])==row['key']
                source['validate_node'](node)
                count[node['origin']['kind']]+=1
                assert [t['precision'] for t in document['tiers']]==[128]
                for step in document['tiers']:
                    count[step['phase']+'_ns']+=step['evaluation_ns']
                scientific.update((source['dumps'](node)+'\n').encode())
    assert not candidates and not kept and exponents==set(itertools.product(range(16),repeat=3))
    assert {k:count[k] for k in shard['rows']}==shard['rows']
    assert size==shard['reconstructed_jsonl_bytes'] and output.hexdigest()==shard['reconstructed_jsonl_sha256']
    return dict(q=q,counts=count,cells=cells,jsonl_sha256=output.hexdigest(),jsonl_bytes=size,box_node_sha256=scientific.hexdigest())
proof={str(shard['prime_support'][-1]):replay(shard) for shard in meta['representation']['shards']}
combined=Counter()
for record in proof.values():combined.update(record['counts'])
for field in ('raw_slots','active_slots','boxes'):assert combined[field]==meta['coverage'][field]
assert combined['nodes']==meta['coverage']['completed_exact_keys']
for stage in ('pilot','window'):assert combined[stage+'_ns']==meta['costs_ns'][stage]
assert {k:combined[k] for k in ('reflection','adjacent')}==meta['coverage']['by_kind']
# Reordered paired coordinates retain their identity; malformed or unsupported boxes fail before output.
for pairs in ([[31,4],[2,3],[3,7]], [[2,0],[3,0],[23,0]]):
    result=subprocess.run([executable],input=json.dumps(pairs).encode()+b'\n',capture_output=True,check=True)
    assert json.loads(result.stdout)==source['make_box'](pairs)
for rejected in ([[2,0],[3,1],[25,0]], [[2,2],[3,2],[31,16]], [[2,-1],[3,1],[23,0]], [[2,0],[2,0],[31,0]]):
    result=subprocess.run([executable],input=json.dumps(rejected).encode()+b'\n',capture_output=True)
    assert result.returncode==2 and not result.stdout
# A foreground caller may wait for a box and check its budget before it submits the next.
from selectors import DefaultSelector, EVENT_READ
assert subprocess.check_output([executable,'--protocol'],input=b'')==b'request-response-v1\n'
with subprocess.Popen([executable],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as server:
    try:
        with DefaultSelector() as events:
            events.register(server.stdout,EVENT_READ)
            for query in ([[2,0],[3,0],[23,0]], [[2,15],[3,15],[31,15]]):
                server.stdin.write(json.dumps(query).encode()+b'\n')
                server.stdin.flush()
                assert events.select(15), "box response buffered until the next input"
                assert json.loads(server.stdout.readline())==source['make_box'](query)
        server.stdin.close()
        assert server.wait(timeout=5)==0 and not server.stderr.read()
    finally:
        if server.returncode is None:
            server.kill()
print(json.dumps(dict(totals=combined, scientific={q:r['box_node_sha256'] for q,r in proof.items()}),sort_keys=True))
