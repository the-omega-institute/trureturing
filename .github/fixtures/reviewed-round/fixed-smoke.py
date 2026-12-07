"""Check both published observer releases against an immutable four-request host run."""
from pathlib import Path
import hashlib
import io
import json
import subprocess
import sys
import tempfile
import zipfile

here = Path(__file__).resolve().parent
expected_run = 47727770001
job_id = 146329902702
head = 'fdd3901de7802500fd2877a75c7c57115f3c6645'
candidate = 'fa89d07ae8da7d571fb6e2bdfa6cb15d9f600e2d'
artifacts = {
    'samples-218-0': (16021862643,'d6efde79f06580deb635980008334343164a6c5ecbbbd7671dc5ade45fa86a21'),
    'comparison-218-0-1': (16021733715,'d21ba03acfefa0db3acc0dea3ac152ee35817430efd2619e8944eab85742ee93'),
}
def api(s):
    return subprocess.check_output(['gh','api','--allow-escape-sequences','repos/the-omega-institute/trureturing/'+s])
def sha(data):
    return hashlib.sha256(data).hexdigest()
def save(file, data):
    file.write_text(json.dumps(data,indent=2)+'\n')
def invoke(program, *args):
    out = subprocess.run([program,*args],capture_output=True)
    return {'exit': out.returncode, 'stdout_sha256':sha(out.stdout), 'diagnostic':out.stderr.decode().strip()}
def main(selected, previous, out):
    sel = json.loads(subprocess.check_output([selected,'identity']))
    old = json.loads(subprocess.check_output([previous,'identity']))
    assert sel['source_sha']=='5ea410d3c2094bee673e6242047be96d634902c9'
    assert old['source_sha']=='75230cbfb92d20dcebeb5276681757f74451553b'
    job = json.loads(api(f'actions/jobs/{job_id}'))
    assert job['head_sha']==head and job['run_id']==expected_run and job['conclusion']=='success'
    assert job['labels']==['ubuntu-24.04-arm']
    for name in ('Start the shared request accounting domain','Measure requests and run the scoped consumers','Measure original Lake requests and run their pinned consumers','Stop the dedicated benchmark service'):
        assert [s['conclusion'] for s in job['steps'] if s['name']==name]==['success'],name
    log=api(f'actions/jobs/{job_id}/logs')
    assert b'Four local requests validated under the same delegated service' in log
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=out) as temp:
        work=Path(temp)
        records={}
        for name,(aid,digest) in artifacts.items():
            raw=api(f'actions/artifacts/{aid}/zip')
            assert sha(raw)==digest
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                if name.startswith('comparison'):
                    data=json.loads(z.read('comparison.json'))
                    assert data['candidate_sha']==candidate and data['candidate_selection']=='reviewed'
                    assert data['historical_head']=='854c1eac3911ec9a2e0a4dfd5da2082a1a50b90a'
                    continue
                assert set(z.namelist())=={f'218-0-local-{mode}.json' for mode in ('historical-1','lake-1','direct-1','direct-2')}
                for f in z.namelist():
                    b=z.read(f)
                    row=json.loads(b)
                    assert row['round']==0 and row['scope']==218 and str(row['run'])==str(expected_run)
                    assert row['integration']==head and row['request_cgroup']['status']==0 and row['compiled_modules']==0
                    assert row['pin']['source_sha']==('a2d75f29ea362eb61e56ac2d3fc2c39ba13e1953' if row['driver']=='historical' else '2357651bf339ec2e691a62f4a8dc8445a09276d4')
                    records[f]={'file':sha(b), 'codes':row['consumers'],'verdicts':row['verdicts'],'outputs':row['outputs']}
                    (work/f).write_bytes(b)
        results = {k:invoke(bin,'check-smoke','paired',work) for k,bin in [('selected',selected),('withdrawn',previous),('restored',selected)]}
        assert [x['exit'] for x in results.values()]==[0,2,0]
        changed=work/'218-0-local-direct-1.json'
        original=changed.read_bytes()
        for key in ('source_inputs_sha256','verdicts','.input.attestation'):
            data=json.loads(original)
            if key.startswith('.'): data['outputs'][key]='0'*64
            elif key=='verdicts': data[key][1]='0'*64
            else: data[key]='0'*64
            save(changed,data)
            results[key]=invoke(selected,'check-smoke','paired',work)
            assert results[key]['exit']==2 and key in results[key]['diagnostic']
        changed.write_bytes(original)
        results['restored_bytes']=invoke(selected,'check-smoke','paired',work)
        assert results['restored_bytes']['exit']==0
        save(out/'result.json',dict(production_run=job['html_url'],head=head,candidate=candidate,job_log_sha256=sha(log),source_artifacts=artifacts,
             issuer=sel,rollback=old,selected_binary=sha(selected.read_bytes()),previous_binary=sha(previous.read_bytes()),samples=records,results=results))
if __name__=='__main__':
    main(*(Path(p).resolve() for p in sys.argv[1:]))
