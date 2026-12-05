"""Controlled GitHub HTTP boundary for the staged publication CLI fixture."""
from email.message import Message
from io import BytesIO
import json
import os
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import OpenerDirector


def open_fixture(self, request, *args, **kwargs):
    url = request.full_url
    method = request.get_method()
    with Path(os.environ["STAGED_HTTP_TRACE"]).open("a") as trace:
        trace.write(f"{method} {url}\n")
    if method != "GET":
        raise AssertionError("publication write attempted")
    fixture = json.loads(Path(os.environ["STAGED_HTTP_FIXTURE"]).read_text())
    status, text = fixture[url]
    body = text.encode()
    headers = Message()
    headers["Content-Length"] = str(len(body))
    if status != 200:
        raise HTTPError(url, status, "fixture response", headers, BytesIO(body))
    response = BytesIO(body)
    response.headers = headers
    response.status = status
    return response


OpenerDirector.open = open_fixture
