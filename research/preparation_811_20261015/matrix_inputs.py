"""Read verified prepared slide polynomials for a subsequent matrix build.

This module does not compute U, V, or annihilation. It fails closed until the
whole 52-slide family is committed, and checks every input and result digest.
"""
import json,sqlite3,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import digest
import structural_burden as B


def load(path=ROOT/'out/preparation_811_packed/family.sqlite',family=None):
    with sqlite3.connect(Path(path).resolve().as_uri()+'?mode=ro',uri=True) as db:
        def value(task,kind,slot):
            row=db.execute('SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.task=? AND b.kind=? AND b.slot=?',
                           (task,kind,str(slot))).fetchone()
            return None if row is None else json.loads(row[0])
        if family is None:
            families=[r[0] for r in db.execute("SELECT task FROM skein_bindings WHERE kind='complete'")]
            if len(families)!=1:raise ValueError('select one complete 52-slide family')
            family=families[0]
        if value(family,'complete',0)!={'slides':52,'annihilation_started':False}:
            raise ValueError('slide family is not complete')
        definition=value(family,'family',0)
        wanted={(name,power) for name in ['left','right'] for power in range(26)}
        inputs={(r['diagram'],r['core_power']):r for r in definition['inputs']}
        if set(inputs)!=wanted:raise ValueError('input coverage mismatch')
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


def slide_rows(path=ROOT/'out/preparation_811_packed/family.sqlite',family=None):
    """Return exact rows accepted by quantum_longitude.SlideReducer(14, rows)."""
    from quantum_longitude import K,t,x,Y
    values,provenance=load(path,family)
    def convert(poly):return Y(sum(K(c)*K(t)**a*K(x)**(b+bb)*Y.gen()**d
                                  for (a,b,bb,d),c in poly.items()))
    rows={14+j:convert(values['right',j])-convert(values['left',j]) for j in range(26)}
    for degree,poly in rows.items():
        if poly.degree()!=degree:raise ValueError('unexpected slide leading degree')
    return rows,provenance
