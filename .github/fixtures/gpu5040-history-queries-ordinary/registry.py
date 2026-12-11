"""Replay the read-only history interface against the six published SQLite records."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import sqlite3
import subprocess
import sys

os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
source, evidence, executable = [Path(arg).resolve() for arg in sys.argv[1:]]
sys.path.insert(0, str(source))
from trial_history import DDL
def digest(data):
    return sha256(data).hexdigest()
files=sorted(evidence.glob('Gpu5040*.result.json'))
assert len(files)==6
samples=[]
for path in files:
    cert=json.loads(path.read_bytes())
    record=cert['verification']
    assert record['source']=='history.sqlite3 / verifications, selected by candidate_sha256'
    samples.append(dict(candidate_sha256=cert['candidate_sha256'],status=record['status'],result=record['result'],updated_utc=record['updated_utc']))
with TemporaryDirectory() as name:
    scratch=Path(name)
    database=scratch/'history.sqlite3'
    with sqlite3.connect(database) as db:
        db.executescript(DDL)
        db.execute('PRAGMA user_version=1')
        for row in samples:
            db.execute('INSERT INTO verifications VALUES (?,?,?,?)',(row['candidate_sha256'],row['status'],json.dumps(row['result'],separators=(',',':'),sort_keys=True),row['updated_utc']))
        # Additional rows exercise each trial filter independently from the published verification records.
        for index,(dimension,status) in enumerate([(13,'completed'),(24,'running'),(13,'interrupted'),(55,'failed')]):
            descriptor=json.dumps({'dimension':dimension,'seed':index},separators=(',',':'),sort_keys=True)
            db.execute('INSERT INTO trials VALUES(?,?,?,?,?,?,?,?,?,?,?)',(str(index),descriptor,status,'/测量/😀/'+str(index),index,'{}',None,'{}','t','t',None))
    before=digest(database.read_bytes())
    unsupported=scratch/'wrong-schema.sqlite3'
    with sqlite3.connect(unsupported) as db:
        db.execute('PRAGMA user_version=9')
    broken=scratch/'invalid.sqlite3'
    broken.write_bytes(b'not a SQLite file')
    observed={}
    for alias,cmd in [('original',[sys.executable,'-B','-S',str(source/'trial_history.py')]),('released',[str(executable)])]:
        env=os.environ|{'GPU5040_SHARED_ROOT':str(scratch),'PYTHONDONTWRITEBYTECODE':'1'}
        results={}
        for label,options,code in [
            ('all',[],0),('completed',['--history-db',database,'--status','completed','--limit','100'],0),
            ('dimension',['--history-db',database,'--dimension','13'],0),('two',['--history-db',database,'--limit','2'],0),
            ('both',['--status','running','--dimension','13'],0),('absent',['--history-db',scratch/'missing'/'history.sqlite3'],0),
            ('unsupported',['--history-db',unsupported],2),('invalid',['--history-db',broken],2),
            ('zero',['--limit','0'],2),('repository',['--history-db',Path(__file__).resolve().parent/'test.sqlite3'],2),
            ('status',['--status','unknown'],2)]:
            run=subprocess.run([*cmd,*options],env=env,capture_output=True)
            assert run.returncode==code,(alias,label,run.stderr)
            if code==0:
                data=json.loads(run.stdout)
                assert set(data)=={'history_db','trials','champions','verifications','legacy_imports'}
                expected={'all':4,'completed':1,'dimension':2,'two':2,'both':0,'absent':0}[label]
                assert len(data['trials'])==expected
                retained=0 if label=='absent' else (2 if label=='two' else 6)
                assert data['verifications']==list(reversed(samples))[:retained]
                assert not run.stderr
            elif label in ('unsupported','invalid','zero','repository'):
                assert b'history error:' in run.stderr
            results[label]=(run.returncode,run.stdout)
        observed[alias]=results
        assert before==digest(database.read_bytes()) and not (scratch/'missing').exists()
        assert not database.with_name(database.name+'-wal').exists()
    assert observed['original'].keys()==observed['released'].keys()
    for name,original in observed['original'].items():
        released=observed['released'][name]
        assert original==released,(name,original[0],released[0],original[1][:200],released[1][:200])
        print(f'{name}: exit={released[0]} stdout_sha256={digest(released[1])}')
