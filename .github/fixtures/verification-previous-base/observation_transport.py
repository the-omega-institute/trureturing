#!/usr/bin/env python3
"""Provide generated Release assets and recorded protected GitHub observations."""
import json,os,shutil,sys
from pathlib import Path
base=Path(os.environ['ROLLING_CASE'])
case=json.loads((base/'case.json').read_bytes());args=sys.argv[1:]
if args[:2]==['api','graphql']:
    print(json.dumps(dict(nodes=case['nodes'],pageInfo=dict(hasNextPage=False,endCursor=None))))
elif args[0]=='api' and len(args)==2:
    route=args[1]
    if '/releases/tags/' in route:
        tag=route.split('/releases/tags/',1)[1]
        print((base/case['releases'][tag]/'metadata.json').read_text())
    else:
        print(json.dumps(json.loads(Path(os.environ['ROLLING_RECORDS']).read_bytes())[route]))
elif args[:2]==['release','download'] and args[-2:]==['--pattern','manifest.json']:
    shutil.copyfile(base/case['releases'][args[2]]/'manifest.json',Path(args[args.index('--dir')+1])/'manifest.json')
else:
    raise SystemExit('Unexpected fixture request '+str(args))
