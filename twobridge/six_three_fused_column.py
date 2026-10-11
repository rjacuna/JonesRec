"""Reduce the independently computed U-on-empty using six complete slides.

U is the boundary longitude trace. This computes one column, not the full
longitude matrix or a peripheral-derived cyclotomic annihilator.
"""
import hashlib
from pathlib import Path
from sage.all import ZZ,matrix
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,polynomial
from six_three_trace_inputs import RUN
from quantum_longitude import K,t,SlideReducer
from k811_longitude_first_jet import product_jet
from le_geometry import peripheral
from figure_eight_pipeline import immutable_export


def run():
    store=Store(DEFAULT_DB);dependencies={}
    def read(name,j):
        slot=f'{name}:{j}';ref=store.get(RUN,'reconstruction',slot)
        if ref is None:raise ValueError('unfinished geometric input '+slot)
        raw=store.get(ref['task'],'result',0)
        if raw is None:raise ValueError('unfinished geometric result '+slot)
        dependencies[slot]={'task':ref['task'],'sha256':digest(raw)}
        return polynomial(raw)
    rows={7+j:read('right',j)-read('left',j) for j in range(6)}
    for degree,row in rows.items():
        if row.degree()!=degree:raise ValueError('unexpected slide degree')
        if row.leading_coefficient()!=-t**(59+16*(degree-7)):
            raise ValueError('unexpected slide pivot')
    raw=read('U',0);value=SlideReducer(7,rows).reduce(raw)
    reduced=matrix(K,7,1,[value[i] for i in range(7)])
    framing=product_jet(peripheral(13,5,0)[0],0)[1](x=-2,y=-2)/6
    if framing not in ZZ:raise ValueError('nonintegral framing')
    reduced*=(-K(t)**3)**(-int(framing))
    record={'schema':'six-three-fused-longitude-trace-empty-v1',
            'dependencies':dependencies,'surface_framing':int(framing),
            'column':list(map(str,reduced.column(0))),
            'slide_pivots':{str(d):str(p.leading_coefficient()) for d,p in rows.items()},
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'full_longitude_matrix_computed':False,'peripheral_PChat_computed':False,
            'actual_C_annihilation_proved':False,'old_stopped_frontier_resumed':False}
    task=digest({'schema':record['schema'],'dependencies':dependencies,'source':record['source_sha256']})
    store.put(task,'result',0,record)
    print('SAVED',immutable_export('six_three_fused_column',record),flush=True)
    print('PASS seven-entry longitude-trace column; no PChat claim',flush=True)
    return record


if __name__=='__main__':run()
