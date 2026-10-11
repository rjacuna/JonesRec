"""Audit which peripheral consequences the completed 6_3 inputs can support.

No smoothing is resumed and no guessed missing row is supplied. The six
available generic equations have unit triangular pivots; their presented
left Ore module is free on the seven remaining basis coordinates. This
observation concerns that incomplete presentation, not the full knot module.
"""
import sys,json,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sage.all import QQ,PolynomialRing
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,polynomial
from six_three_trace_inputs import RUN
from six_three_unboil import read_operator
from figure_eight_pipeline import immutable_export
from quantum_longitude import K,t,x
store=Store(DEFAULT_DB);deps={}
def read(name,j):
 slot=f'{name}:{j}';ref=store.get(RUN,'reconstruction',slot)
 raw=store.get(ref['task'],'result',0)
 deps[slot]={'task':ref['task'],'sha256':digest(raw)}
 return polynomial(raw)
rows=[read('right',j)-read('left',j) for j in range(5)]
u=read('U',0)
pivots=[]
for p,degree in zip(rows+[u],range(7,13)):
 assert p.degree()==degree
 c=p.leading_coefficient()
 assert c and all(j==0 for i,j in c.numerator().dict())
 assert all(j==0 for i,j in c.denominator().dict())
 assert all(not coefficient or (all(j%2==0 for i,j in coefficient.numerator().dict()) and all(j==0 for i,j in coefficient.denominator().dict())) for coefficient in p)
 pivots.append({'degree':degree,'coefficient':str(c),'inverse':str(1/c)})
record={'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'schema':'six-three-partial-geometric-presentation-v1','candidate_H':read_operator('C'),
 'dependencies':deps,'generic_coefficient_field':'Q(t); not the regular specialization ring','slide_relations':list(map(str,rows)),'raw_U_empty':str(u),
 'unit_pivots':pivots,'free_remaining_generators':list(range(7)),
 'completed_cyclotomic_peripheral_certificate':False,
 'kernel_transport_is_not_peripheral_unboiling':True,
 'proof':'After inverse Habiro, replace every coefficient polynomial in x^2 by the corresponding polynomial in Z+2, Z=q*s+1/(q*s)+E^-1. This sends each nonzero t-only leading coefficient to a unit in the constant coefficient field. The five independent slide rows have consecutive unit pivots at generators y^7,...,y^11. The raw trace equation for U acting on empty has a nonzero t-only coefficient at y^12, so after the preceding five eliminations it has a sixth unit pivot at y^12. Trace normalization multiplies this last row by a nonzero t-only scalar and does not change its pivot. All six rows have zero entries above their pivots. Therefore triangular elimination presents a free left Ore module on y^0,...,y^6. No nonzero scalar Ore multiple of y^0 belongs to the left row span of THESE SIX generic relations. Stored H cannot change that fact. New independent geometric relations, or a different complete presentation, are necessary to derive a cyclotomic peripheral operator. This statement concerns the available generic relations, not nonexistence of a certificate using the full skein presentation or boundary equations.',
 'stopped_contraction_restarted':False,'lean_certified':False}
store.put(digest({'schema':record['schema'],'dependencies':deps,'H':record['candidate_H'],'source':record['source_sha256']}),'result',0,record)
print('SAVED',immutable_export('six_three_partial_geometric_presentation',record),flush=True)
print('PASS unit pivots',[(p['degree'],p['coefficient']) for p in pivots],flush=True)
