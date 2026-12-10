import os,sys
from pathlib import Path
assert sys.argv[1]=='ask' and (Path(os.environ['OP_STATE'])/'gptpro.lock').is_dir()
Path(os.environ['BROKER_INPUT']).write_bytes(Path(sys.argv[2]).read_bytes())
Path(sys.argv[3]).write_text('local replay')
