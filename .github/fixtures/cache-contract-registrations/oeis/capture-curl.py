#!/usr/bin/env python3
"""Serve the two captured responses to the historical and issued production commands."""
from pathlib import Path
import os
import sys

args = sys.argv[1:]
url = args[-1]
fixtures = Path(os.environ['READINGS_CAPTURE_DIR'])
case = os.environ['READINGS_CASE']
if url == 'https://oeis.org/search?fmt=text&q=id:A034448':
    sys.stdout.buffer.write((fixtures/'oeis.response').read_bytes())
elif url == 'https://export.arxiv.org/api/query?search_query=all%3A%22A034448%22&max_results=20':
    data = (fixtures/'arxiv.response').read_bytes()
    code = '503' if case=='arxiv-503' else '200'
    if '-o' in args:
        Path(args[args.index('-o')+1]).write_bytes(data)
        print(code,end='')
    else:
        sys.stdout.buffer.write(data+b'\n'+code.encode())
else:
    raise SystemExit('unexpected recorded URL '+repr(url))
