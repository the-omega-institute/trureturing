"""Run the published #217 real-Lake fixture using the selected consumer's actual recovery step."""
from pathlib import Path
import argparse
import hashlib
import json
import sys

parser=argparse.ArgumentParser()
parser.add_argument('kit',type=Path)
parser.add_argument('workflow',type=Path)
parser.add_argument('output',type=Path)
args=parser.parse_args()
kit=args.kit.resolve()
sys.path.insert(0,str(kit))
import focused
source=args.workflow.read_text()
# The historical kit prepares exactly its own fixture sources and package pins.
# Supply the reviewed workflow bytes to the same step extractor and shell runner.
focused.adopt.render_workflow=lambda historical: source
focused.focused(args.output,kit/'published.json')
record=json.loads((args.output/'lake-replay.json').read_bytes())
expect={'full','scoped','v5_scoped'}
assert set(record['readbacks'])==expect and record['package_origin']=='published'
assert {name: [r['status'] for r in entries] for name,entries in record['readbacks'].items()} == {
    'full':['unpacked'], 'scoped':['scoped'], 'v5_scoped':['scoped']}
assert len(record['hashes'])==2 and record['negative_cases']==5
(args.output/'workflow-sha256').write_text(hashlib.sha256(source.encode()).hexdigest()+'\n')
