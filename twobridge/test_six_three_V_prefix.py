"""A shared U prefix gives precisely the fresh second-slope contraction."""
from fractions import Fraction
from sage.all import PolynomialRing
from six_three_V_moments import run,specialize_rules,KL,cup,cap,act,apply_loop,colored_weight
from le_geometry import peripheral
from punctured_fusion import compile_morse
from skein_store import Store
from trefoil_pipeline import DEFAULT_DB

a,b=4,3;record=run(a,b);field,A=specialize_rules(1000003,2)
P=PolynomialRing(field,'w');w=P.gen();boundary=(a,a);values={(2*b,):P(1)}
diagram=compile_morse([peripheral(13,5,1)[0]],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
for event in diagram['instructions']:
    kind,*args=event
    if kind=='cup':boundary,values=cup(boundary,values,args[0],1)
    elif kind=='cap':boundary,values=cap(boundary,values,args[0])
    elif kind=='crossing':boundary,values=act(boundary,values,*args)
    else:values=apply_loop(boundary,values,*args,weight=lambda d:w**d)
assert boundary==(a,a) and set(values)=={(2*b,)}
moments=values[2*b,]*(-A**3)**(-9-diagram['writhes'][0])
expected=[sum(c*colored_weight(j,d) for d,c in moments.dict().items()) for j in range(7)]
assert list(map(int,expected))==record['colored_pairings']
assert Store(DEFAULT_DB).get(record['task'],'prefix_seed',0)['literal_instruction_prefix_equal']
print('PASS seven V core insertions agree between fresh fusion and reused U frontier')
