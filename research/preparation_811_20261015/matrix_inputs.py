"""Read verified prepared slide polynomials for a subsequent matrix build.

This module does not compute U, V, or annihilation. It fails closed until the
whole 52-slide family is committed, and checks every input and result digest.
"""
import gzip,json,sqlite3,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import digest
import structural_burden as B


def _validated(value,family):
    if value(family,'complete',0)!={'slides':52,'annihilation_started':False}:
        raise ValueError('slide family is not complete')
    definition=value(family,'family',0)
    wanted={(name,power) for name in ['left','right'] for power in range(26)}
    inputs={(r['diagram'],r['core_power']):r for r in definition['inputs']}
    if len(definition['inputs'])!=52 or set(inputs)!=wanted:raise ValueError('input coverage mismatch')
    polynomials={};dependencies={}
    for name,power in sorted(wanted):
        binding=value(family,'slide',f'{name}:{power}')
        if binding is None or not binding['marked_move_replay']:raise ValueError('missing marked slide')
        result=value(binding['task'],'result',0);source=inputs[name,power]
        if digest(result)!=binding['result_sha256']:raise ValueError('result digest mismatch')
        if result['spec_sha256']!=digest(source['selected_spec']):raise ValueError('diagram mismatch')
        if result['source_sha256']!=digest(definition['sources']):raise ValueError('source manifest mismatch')
        B.replay_moves(source['source_spec'],source['selected_moves'],source['selected_spec'])
        polynomials[name,power]=B.U.decode(result['polynomial'])
        dependencies[f'{name}:{power}']={'task':binding['task'],'sha256':binding['result_sha256']}
    return polynomials,{'family':family,'dependencies':dependencies,'rank':14,'maximum_degree':39}


def load(path=ROOT/'out/preparation_811_packed/family.sqlite',family=None):
    path=Path(path)
    if path.suffix=='.gz':
        reports=json.loads(gzip.decompress(path.read_bytes()))
        candidates=[r for r in reports if r['complete'] and (family is None or r['family']==family)]
        if len(candidates)!=1:raise ValueError('select one complete 52-slide family')
        report=candidates[0];family=report['family'];facts={}
        if len(report['records'])!=52:raise ValueError('bundle coverage mismatch')
        facts[family,'complete','0']={'slides':52,'annihilation_started':False}
        facts[family,'family','0']={'inputs':report['inputs'],'sources':report['sources']}
        for row in report['records']:
            key=(family,'slide',f"{row['diagram']}:{row['core_power']}")
            if key in facts:raise ValueError('duplicate bundle slide')
            facts[key]={k:v for k,v in row.items() if k!='result'}
            facts[row['task'],'result','0']=row['result']
        return _validated(lambda t,k,s:facts.get((t,k,str(s))),family)
    with sqlite3.connect(path.resolve().as_uri()+'?mode=ro',uri=True) as db:
        def value(task,kind,slot):
            row=db.execute('SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.task=? AND b.kind=? AND b.slot=?',
                           (task,kind,str(slot))).fetchone()
            return None if row is None else json.loads(row[0])
        if family is None:
            families=[r[0] for r in db.execute("SELECT task FROM skein_bindings WHERE kind='complete'")]
            if len(families)!=1:raise ValueError('select one complete 52-slide family')
            family=families[0]
        return _validated(value,family)


def as_y_polynomial(poly):
    """Build each rational coefficient once, clearing Laurent monomials."""
    from quantum_longitude import K,t,x,Y,TX
    grouped={}
    for (a,b,bp,d),c in poly.items():
        p=grouped.setdefault(d,{});m=(a,b+bp);p[m]=p.get(m,0)+c
    coefficients={}
    for d,p in grouped.items():
        p={m:c for m,c in p.items() if c}
        if not p:continue
        a0=min(0,min(a for a,b in p));b0=min(0,min(b for a,b in p))
        numerator=TX({(a-a0,b-b0):c for (a,b),c in p.items()})
        coefficients[d]=K(numerator)*K(t)**a0*K(x)**b0
    return Y(coefficients)


def slide_rows(path=ROOT/'out/preparation_811_packed/family.sqlite',family=None):
    """Return exact rows accepted by quantum_longitude.SlideReducer(14, rows)."""
    values,provenance=load(path,family);rows={}
    for j in range(26):
        left,right=values['left',j],values['right',j]
        relation={m:right.get(m,0)-left.get(m,0) for m in left.keys()|right.keys()}
        rows[14+j]=as_y_polynomial(relation)
    for degree,poly in rows.items():
        if poly.degree()!=degree:raise ValueError('unexpected slide leading degree')
    return rows,provenance
