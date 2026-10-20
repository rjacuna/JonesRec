from generic import *
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'skein'))
import recoupling as KL
args=[(label(1),label(1),ZERO,aa,aa,aa+1),(aa,label(1),aa+1,aa,bb+bb,aa+1),(aa,label(1),aa-1,aa,bb+bb,aa+1)]
for vals in args:
 value=recouple(*vals)
 numbers=[a*17+b*6+c for a,b,c in vals]
 got=KL.R(value(A=KL.A,u=KL.A**17,v=KL.A**6));expected=KL.recouple(*numbers)
 assert got==expected,(vals,got,expected)
 print('PASS symbolic F',vals,flush=True)
colors=(aa,aa);states={(bb+bb,):F(1)}
for event in [('cup',0),('cup',3),('crossing',2,1),('crossing',4,-1)]:
 colors,states=step(colors,states,event)
 print('event',event,'states',len(states),flush=True)
print('PASS affine symbolic operations')
