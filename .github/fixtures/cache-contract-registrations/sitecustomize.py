"""Read each completed measurement without changing the author command or its inputs."""
import os
from pathlib import Path
import shutil
import sys

if Path(sys.argv[0]).resolve() == Path(os.environ['FROZEN_SHARD_DRIVER']):
    folder = Path(os.environ['FROZEN_SHARD_OUTPUT'])
    sequence = []
    def observe(frame, event, result):
        if event != 'return' or frame.f_code.co_name != 'run' or frame.f_code.co_filename != sys.argv[0]:
            return
        args = frame.f_locals['args']
        if 'measure-dependencies' not in args and args[0] != 'tools/scripts/agent/frozen-dependencies.sh':
            return
        request, response = map(Path, args[-2:])
        sequence.append(len(sequence)+1)
        position = str(sequence[-1])
        shutil.copyfile(request, folder/(position+'-request.json'))
        shutil.copyfile(response, folder/(position+'-response.json'))
        if position == '5':
            sys.setprofile(None)
    sys.setprofile(observe)
