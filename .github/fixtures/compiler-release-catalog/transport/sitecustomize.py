"""Supply the catalog fixture's responses at the HTTP socket boundary."""
import json
import os
from pathlib import Path
from email.message import Message
from io import BytesIO
from urllib.error import HTTPError
from urllib.request import OpenerDirector

def fixture(self, request, *args, **kwargs):
    trace = Path(os.environ['CATALOG_TRACE'])
    rows = trace.read_text().splitlines() if trace.exists() else []
    sequence = json.loads(os.environ['CATALOG_RESPONSES'])
    assert request.full_url.startswith('https://api.github.com/repos/')
    assert request.get_header('Authorization') == 'Bearer local-fixture'
    assert request.get_header('Accept') == 'application/vnd.github+json'
    assert request.get_header('User-agent') == 'trureturing-generation'
    assert 0 < kwargs['timeout'] <= 120
    if request.method == 'POST':
        assert request.get_header('Content-type') == 'application/json'
    fields = {'method':request.method, 'url':request.full_url,'payload':json.loads(request.data) if request.data else None}
    fields['wire'] = request.data.decode('ascii') if request.data is not None else None
    with trace.open('a') as stream:
        print(json.dumps(fields),file=stream)
    code, value, *extra = sequence[len(rows)]
    body = value.encode() if isinstance(value, str) else json.dumps(value).encode()
    headers = Message()
    for key, value in (extra[0] if extra else {}).items():
        headers[key] = value
    headers['Content-Length'] = str(len(body))
    if code >= 300:
        raise HTTPError(request.full_url,code,'fixture response',headers,BytesIO(body))
    response = BytesIO(body)
    response.headers = headers
    response.status = code
    return response

OpenerDirector.open = fixture
