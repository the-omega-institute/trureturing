"""Readiness FIFO helpers reused from the prior live-contract fixture."""
from contextlib import contextmanager
import json
import os
import select

@contextmanager
def ready_fifo(path):
    os.mkfifo(path)
    fd = os.open(path, os.O_RDWR | os.O_NONBLOCK)
    try:
        yield fd
    finally:
        os.close(fd)

def read_ready(fd, timeout=40):
    if not select.select([fd], [], [], timeout)[0]:
        raise TimeoutError('child did not signal readiness')
    return json.loads(os.read(fd, 4096))
