"""Recover the known 6_3 classical left multiplier with H kept fixed."""
import json
from sage.all import GF,PolynomialRing
from six_three_modular_green import search
from six_three_unboil import read_operator
from trefoil_pipeline import ROOT

field=GF(1000003)
data=json.loads((ROOT/'aj/data/six_three_classical_intertwiner_e73f723f3cb3a27b.json').read_text())
known=json.loads((ROOT/'aj/data/six_three_classical_green_73c52db962847de5.json').read_text())
H=read_operator('C')
trace={'design':{'prime':1000003,'parameter':1},'q':1,'v':1,'U':data['classical_U'],
       'H_coefficients':[[i,j,int(field(c))] for i,j,e,c in H['coefficients']]}
certificate=search(trace,max_left_order=2,max_degree=8)
assert certificate is not None and certificate['left_multiplier_order']==2
K=PolynomialRing(field,'s').fraction_field()
left=list(map(K,certificate['left_multiplier']))
assert [c/left[-1] for c in left]==list(map(K,known['left_multiplier']))
print('PASS fixed-H left multiplier recovered independently; agrees with the known classical certificate')
