"""Enforce durable U publication; Hhat is an explicitly requested route."""
import json
from pathlib import Path
from skein_store import digest

def require_u_published(store,launch,folder):
    u=store.get(launch,'matrix','U');path=Path(folder)/'U.json'
    if u is None or not path.exists() or digest(json.loads(path.read_text()))!=digest(u):
        raise ValueError('V requires matching durably published U')


def require_u_and_h(store,launch,folder):
    folder=Path(folder);u=store.get(launch,'matrix','U');h=store.get(launch,'H_certificate',0)
    if u is None or h is None:raise ValueError('V requires saved U and Hhat certificate')
    for name,value in [('U.json',u),('H_certificate.json',h)]:
        if not (folder/name).exists() or digest(json.loads((folder/name).read_text()))!=digest(value):
            raise ValueError('V requires matching published '+name)
