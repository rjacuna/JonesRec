"""Pinned receipt loading and independent annihilation replay in a separate store."""
import importlib.machinery
import importlib.util
import json
import sqlite3
import sys
from pathlib import Path
from .storage import ROOT, digest
from .algebra import from_stored
from .sequence import K,qu

from jonesrec._receipts import DEFAULTS


def receipt(path):
    path=Path(path).resolve();d=json.loads(path.read_text());record=d['design']['stored_A']
    P=from_stored(record)
    knot=d['design'].get('knot',d['design'].get('geometry',{}).get('knot'))
    return P, {'knot':knot,'stored_operator':record,'receipt_sha256':digest(d),
               'receipt':str(path),'coordinate':'Q f(n)=q^n f(n), f(n)=J(n+1)'},d


def assumed_input(entry):
    """Pin a stored operator; do not promote its fitted range to annihilation."""
    entry = str(entry)
    path=Path(entry)
    if not path.exists():path=ROOT/'out/qholo'/(entry+'_ahat.json')
    if path.is_file():
        raw=path.read_bytes()
        d=json.loads(raw)
    elif Path(entry).name == entry and not Path(entry).suffix:
        from aj.opstore import OpStore
        store = ROOT/'out/jonesrec_ops.sqlite'
        if not store.is_file():
            raise FileNotFoundError(store)
        terms, revision = OpStore(store).best(entry,'A')
        if not terms:
            raise FileNotFoundError(f'No stored Jones operator for {entry}')
        d={'knot':entry,'kind':'A','order':revision['ord'],
           'coefficients':[[b,j,e,c] for (b,j,e),c in sorted(terms.items())],
           'provenance':{'store':'out/jonesrec_ops.sqlite','revision':revision['id']}}
        raw=(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n').encode()
    else:
        raise FileNotFoundError(path)
    if d.get('kind')!='A':raise ValueError('an assumed input must be a stored A operator')
    record={'order':int(d['order']),'coefficients':d['coefficients']}
    import hashlib
    sha=hashlib.sha256(raw).hexdigest()
    directory=ROOT/'out/minimality/inputs';directory.mkdir(parents=True,exist_ok=True)
    pinned=directory/(d['knot']+'_'+sha[:16]+'.json')
    if pinned.exists():
        if pinned.read_bytes()!=raw:raise ValueError('immutable input conflict')
    else:
        with pinned.open('xb') as f:f.write(raw)
    binding={'knot':d['knot'],'stored_operator':record,'receipt_sha256':digest(d),
             'receipt':str(pinned),'coordinate':'Q f(n)=q^n f(n), f(n)=J(n+1)'}
    ann={'verified':False,'assumed':True,'receipt_sha256':binding['receipt_sha256'],
         'scope':'user-assumed all-index annihilation of J; no annihilation replay',
         'lean_certified':False,'valid_from':0}
    return from_stored(record),binding,ann


def conditional_result(result):
    """Make the hypothesis visible in both machine status and checking scope."""
    if result['annihilation'].get('assumed'):
        result['conditional_minimality_verified']=result['status']=='minimal'
        if result['status']=='minimal':result['status']='conditional-minimal'
        result['minimality_verified']=False
        result['checking_scope']='conditional on stored operator annihilating J for all indices; '+result.get('checking_scope','exact algebra')
    return result


def replay(path,store):
    _,binding,d=receipt(path)
    if 'matrix_source' in d and 'forward_action' in d:
        loader=importlib.machinery.SourceFileLoader('minimality_longitude_verifier',str(ROOT/'twobridge/certify_knot.sage'))
        spec=importlib.util.spec_from_loader(loader.name,loader);module=importlib.util.module_from_spec(spec);loader.exec_module(module)
        checked=module.verify_export(str(path),store)
        scope='exact longitude algebra relative to identified geometric matrix inputs'
    else:
        from verify_stored_annihilation import verify_payload
        checked=verify_payload(d)
        scope='independent geometric trace, transport and residual replay'
    if checked.get('stored_A_in_Ann_J') is not True:raise ValueError('annihilation replay failed')
    return {'verified':True,'receipt_sha256':binding['receipt_sha256'],'scope':scope,
            'lean_certified':False,'valid_from':0}


def honest_values(knot,path=None,limit=32):
    """Read-only independent anchors; existing caches and manifests stay untouched."""
    path=Path(path or ROOT/'out/jonesrec.sqlite').resolve()
    sys.path.insert(0,str(ROOT/'skein'))
    from import_cache import parse
    with sqlite3.connect(path.as_uri()+'?mode=ro',uri=True) as db:
        rows=db.execute('SELECT n,value FROM honest WHERE knot=? AND n<=? ORDER BY n',(knot,limit)).fetchall()
    if not rows:raise ValueError('missing independent sequence anchors for '+str(knot))
    values={}
    for n,v in rows:
        terms=parse(v); low=min(terms,default=0)
        values[int(n)-1]=K(qu.parent()({int(e)-low:c for e,c in terms.items()}))*K(qu)**low
    return values
