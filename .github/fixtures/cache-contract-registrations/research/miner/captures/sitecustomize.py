"""Replay the OEIS server's captured responses, preserving search versus entry URLs."""
from io import BytesIO
from pathlib import Path
from urllib.parse import parse_qs, urlsplit
from urllib.request import Request
import urllib.request
import os

capture=Path(__file__).resolve().parent
def open_recorded(request,*args,**kwargs):
    assert isinstance(request,Request)
    link=urlsplit(request.full_url)
    assert (link.scheme,link.netloc,link.path)==('https','oeis.org','/search')
    arguments=parse_qs(link.query)
    assert arguments.get('fmt')==['text']
    ident,=arguments['q']
    if ident=='id:REFUSE':
        raise OSError('recorded transport refusal')
    assert ident in ('id:A193649','id:A034693')
    if 'start' in arguments:
        assert arguments['start']==['0']
        variant='search'
    else:variant='entry'
    return BytesIO((capture/(ident[3:]+'-'+variant+'.response')).read_bytes())
urllib.request.urlopen=open_recorded
