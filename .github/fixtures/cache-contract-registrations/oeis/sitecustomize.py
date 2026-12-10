"""Give the old urllib scanner the same recorded OEIS response supplied to the Rust driver."""
import io
import os
import urllib.request
from pathlib import Path
from urllib.parse import unquote

def recorded_url(request, *args, **kwargs):
    url = unquote(request.full_url)
    assert url == 'https://oeis.org/search?fmt=text&q=id:A034448', url
    return io.BytesIO((Path(os.environ['READINGS_CAPTURE_DIR'])/'oeis.response').read_bytes())

urllib.request.urlopen=recorded_url
