import re,json
from pathlib import Path
from sage.all import PolynomialRing,QQ,sage_eval
P=PolynomialRing(QQ,names=('v','N'));F=P.fraction_field();v,N=map(F,P.gens());x=v**2*N**2;u=v**4*N**2
base=Path('lean/JonesRec')
def expr(path,name,Y):
 s=(base/path).read_text();m=re.search(r'^def '+name+r'\b[^\n]*?:=\s*([^\n]+)',s,re.M)
 if not m:raise ValueError((path,name))
 return F(sage_eval(m.group(1).replace(': K',''),locals={'v':v,'N':N,'Y':Y}))
gc=(-v**10*N**4+2*v**6*N**2-v**4)/((v**2*N**2-1)*(v**4*N**2-1)**2)
gs=(v**8*N**4-3*v**4*N**2+2*v**2)/((v**2*N**2-1)*(v**4*N**2-1))
birth=(-v**11*N**4+v**9*N**4)/(-v**10*N**6+v**8*N**4+2*v**6*N**4-2*v**4*N**2-v**2*N**2+1)
def retain(a):return [a[0],a[1],a[2],a[4],a[5],a[6],a[7],a[8]-a[12]*gc,a[10],a[11]-a[12]*gs,-a[12]*birth]
co='Skein/K811Color2FirstAxisMovingPoleProducts811/Core.lean'
a=[]
for i in range(13):
 num=expr(co,'coefficientNumerator'+str(i),u)
 den=expr(co,'coefficientDenominator'+str(i),0)-expr(co,'coefficientDenominator'+str(i),1)
 a.append(num/den if num else F(0))
common='Skein/K811Color2MovingPoleBornCommon811.lean'
c=expr(common,'constantCoefficient',0);p=expr(common,'poleCoefficient',0)
r=[v*(c+p/(u-1/u))*b for b in retain(a)]
cs=[]
for i in range(15):
 cs.append(expr('Holonomic/FirstK2CoefficientRecipes811.lean','numerator'+str(i),x)/expr('Skein/K811Color2MovingPoleBornCanceledCoefficients811.lean','canceledDenominator'+str(i),x))
z=F(0)
r0=retain([cs[0],cs[1],cs[2],z,cs[3],cs[4],cs[5],cs[6],cs[7],z,cs[8],cs[9],z])
r1=retain([z,z,z,z,z,cs[10],z,cs[11],cs[12],z,z,cs[13],cs[14]])
idx=-N**2*x**2*(v**2-1)**4/((v**2*x-1)**2*(v**4*N**2*x-1))
dc=-v**3*(v**2*x-1)/(v**2-1)**2
dm=-v*(v**2*x-1)*(v**2*x-v**4*N**2)/(x*(v**2-1)**2*(v**4*N**2))
ds=-v*(v**2*x-1)*(x-1)/(x*(v**2-1)**2)
rows=[[z]*11 for _ in range(11)];rows[0]=r0;rows[4]=r1
rows[1][0]=idx*dc;rows[1][1]=idx*dm
rows[5][4]=idx*dc;rows[5][5]=idx*dm
rows[6][4]=idx*dc;rows[6][6]=idx*ds
res=[sum(r[i]*rows[i][j] for i in range(11)) for j in range(11)]
for j,e in enumerate(res):
 print(json.dumps({'coordinate':j,'zero':not bool(e),'numerator':str(e.numerator().factor()) if e else "0",'denominator':str(e.denominator().factor())}),flush=True)
for name,arr in [('future',r),('rank0',r0),('rank1',r1)]:
 for j,e in enumerate(arr):
  print(name,j,str(e.numerator().factor()) if e else '0', '/',str(e.denominator().factor()),flush=True)
