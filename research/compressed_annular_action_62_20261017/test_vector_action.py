"""Check the packed reverse circuit against the saved independent expanded 5_2 action."""
import json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'twobridge'),str(HERE),str(ROOT/'research/compressed_annular_action_61_20261017')]
from capped_action import C
from vector_action import VectorAction
p=ROOT/'research/symbolic_annular_action_52_20261017/measured'
d=json.loads((p/'U_geometry.json').read_text())
edges={(v,h):((u,j),(a,b)) for v,h,u,j,a,b in d['parts']['annulus']}
outer=C.read('U_outer.json')
a=VectorAction(edges,8,reverse=True).apply(outer)
b=C.ObservableAction(C.read('U_annulus.json'),8).apply(outer)
assert a==b
print('PASS: exact reverse packed/expanded action equality on saved 5_2 outer tangle')
