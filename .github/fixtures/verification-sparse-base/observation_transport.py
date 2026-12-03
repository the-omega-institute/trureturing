#!/usr/bin/env python3
"""Replay saved GitHub observations and the explicitly generated release assets."""
import json, os, shutil, sys
from pathlib import Path
area = Path(os.environ['ROLLING_CASE'])
case = json.loads((area / 'case.json').read_bytes())
args = sys.argv[1:]
if args[:2] == ['api','graphql']:
    print(json.dumps(dict(nodes=case['nodes'],pageInfo=dict(hasNextPage=False,endCursor=None))))
elif args[0] == 'api' and len(args) == 2:
    path = args[1]
    if path == case['release_path']:
        print(json.dumps(case['release']))
    else:
        records=json.loads(Path(os.environ['ROLLING_RECORDS']).read_bytes())
        print(json.dumps(records[path]))
elif args[:2] == ['release','download'] and args[2] == case['release']['tag_name'] and args[-2:] == ['--pattern','manifest.json']:
    shutil.copyfile(area/'manifest.json',Path(args[args.index('--dir')+1])/'manifest.json')
else:
    raise SystemExit('Unexpected fixture request '+str(args))
