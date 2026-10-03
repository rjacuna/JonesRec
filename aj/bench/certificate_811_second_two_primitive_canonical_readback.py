"""Independent exact replay of canceled incident recipes against all396 portable weights."""
import ast,hashlib,json,re,time
from pathlib import Path
from sage.all import QQ,PolynomialRing
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'

def main():
 start=time.perf_counter(); path=OUT/'actual_integrated_second_two_primitive.json'
 bank=json.loads(path.read_text()); P=PolynomialRing(QQ,names=('v','N','Z')); K=P.fraction_field()
 vp,Np,Zp=P.gens(); R=PolynomialRing(K,'Y'); T=R.fraction_field(); v,N,Z=map(T,[vp,Np,Zp]);Y=T.gen()
 env=dict(v=v,N=N,Y=Y,Z=Z)
 def parse(text):
  text=text.replace(' : K','').replace('^','**'); tree=ast.parse(text,mode='eval')
  def go(node):
   if isinstance(node,ast.Expression):return go(node.body)
   if isinstance(node,ast.Name) and node.id in env:return env[node.id]
   if isinstance(node,ast.Constant) and isinstance(node.value,int):return T(node.value)
   if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):return -go(node.operand)
   if isinstance(node,ast.BinOp):
    a,b=go(node.left),go(node.right)
    if isinstance(node.op,ast.Add):return a+b
    if isinstance(node.op,ast.Sub):return a-b
    if isinstance(node.op,ast.Mult):return a*b
    if isinstance(node.op,ast.Div):return a/b
    if isinstance(node.op,ast.Pow):return a**int(b)
   raise ValueError('Unexpected literal expression')
  return go(tree)
 recipes=(ROOT/'lean/JonesRec/Holonomic/FirstK2CoefficientRecipes811.lean').read_text()
 nums=[];dens=[]
 for i in range(15):
  nums.append(parse(re.search(rf'def numerator{i} .*?: K :=\n  (.*?)\n',recipes).group(1)))
  dens.append(parse(re.search(rf'def factorDenominator{i} .*?: K :=\n  (.*?)\n',recipes).group(1).replace('*(Y-N^2)','')))
 def scalar(rec):return K(P({tuple(e):QQ(c) for e,c in rec['numerator']}))/P({tuple(e):QQ(c) for e,c in rec['denominator']})
 def pair(rec):return tuple(R([scalar(c) for c in rec[k]]) for k in ['numerator','denominator'])
 source=(ROOT/'lean/JonesRec/Holonomic/SecondSourceTwoPrimitiveCanonical811.lean').read_text()
 required='![a 0,a 1,a 2,a 4,a 5,a 6,a 7,'
 assert required in source and 'a 8-a 12*RankFourPrimitive811.gConst' in source
 a=-v*(v**2*Y*Z-1)/(Z*(v**2-1)**2)
 b=(v**2*N**2-Y)*(v**2*N**2-Z)/(N**2*Y*Z*v*(v**2-1)**2*(v**6*N**4-1))
 c=(v**2*N**2-Y)*(v**4*N**2*Y-1)/(N**2*Y*v*(v**2-1)**2)
 node=[[a,b],[T(0),c]]
 const=-v**3*(v**2*Y-1)/(v**2-1)**2
 mixed=-v*(v**2*Y-1)*(v**2*Y-v**4*N**2)/(Y*(v**2-1)**2*(v**4*N**2))
 selfc=-v*(v**2*Y-1)*(Y-1)/(Y*(v**2-1)**2)
 top=-v**5*(v**2*N**2-1)*(v**2*N**2-Y)/((v**2-1)**2*(v**6*N**4-1))
 topmult=c
 direct=[[const,mixed,-top,top*(v**2*N**2-1/(v**4*N**2)),0,0,0,0,0,0],
  [0,0,topmult,0,0,0,0,0,0,0],[0,0,0,topmult,0,0,0,0,0,0],
  [0,0,0,0,const,mixed,0,-top,top*(v**2*N**2-1/(v**4*N**2)),0],
  [0,0,0,0,const,0,selfc,-top,0,top*(v**2*N**2-1/v**2)],
  [0,0,0,0,0,0,0,topmult,0,0],[0,0,0,0,0,0,0,0,topmult,0],
  [0,0,0,0,0,0,0,0,0,topmult]]
 coords=mutations=0;seen=set()
 for kind in range(2):
  w=[v**2*num/den if kind==0 else -num/(v**2*Y*N**2*den) for num,den in zip(nums,dens)]
  rec=[w[0:3]+[0]+w[3:8]+[0]+w[8:10]+[0],
   [0,0,0,0,0,w[10],0,w[11],w[12],0,0,w[13],w[14]]]
  gconst=(-v**10*N**4+2*v**6*N**2-v**4)/((v**2*N**2-1)*(v**4*N**2-1)**2)
  gself=(v**8*N**4-3*v**4*N**2+2*v**2)/((v**2*N**2-1)*(v**4*N**2-1))
  den=-v**10*N**6+v**8*N**4+2*v**6*N**4-2*v**4*N**2-v**2*N**2+1
  birth=(-v**11*N**4+v**9*N**4)/den
  reduced=[[ar[j] for j in [0,1,2,4,5,6,7]]+[ar[8]-ar[12]*gconst,ar[10],ar[11]-ar[12]*gself,-ar[12]*birth] for ar in rec]
  idx=v**2*N**2*Y**2*(v**2-1)**4/((v**2*Y-1)**2*(v**4*N**2*Y-1)) if kind==0 else -Y*(v**2-1)**4/(v**2*(v**2*Y-1)**2*(v**4*N**2*Y-1))
  incidents=[reduced[0]]+[[idx*T(x) for x in ar]+[0] for ar in direct[:3]]+[reduced[1]]+[[idx*T(x) for x in ar]+[0] for ar in direct[3:]]+[[T(0)]*10+[idx*topmult]]
  phi=Y-v**2*N**2 if kind==0 else 1/Y-1/(v**2*N**2)
  for leaf in bank['records']:
   if leaf['kind']!=kind:continue
   row,col=leaf['row'],leaf['col'];i,t=divmod(row,4);j,d=divmod(col,4)
   prod=incidents[i][j]*node[t//2][d//2]*int(t%2==d%2)
   expected=prod-phi*int(row==col)
   en,ed=R(expected.numerator()),R(expected.denominator());wn,wd=pair(leaf['weight'])
   assert wn*ed==wd*en and (wn+wd)*ed!=wd*en
   pn,pd=R(prod.numerator()),R(prod.denominator());dn=pd(K(Np**2));assert dn
   upper=pn(K(Np**2))/dn
   assert upper==scalar(leaf['upper']) and upper+1!=scalar(leaf['upper'])
   coords+=1;mutations+=2;seen.add((kind,row,col))
 report=dict(status='exact_canonical_incident_source_readback',coordinates=coords,mutations_rejected=mutations,
  scalar_recipes=15,direct_index_cancellations=1,source_sha256=hashlib.sha256(recipes.encode()).hexdigest(),
  artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),lean_source_sha256=hashlib.sha256(source.encode()).hexdigest(),kernel_checked=False,seconds=time.perf_counter()-start)
 assert coords==396 and len(seen)==396
 (OUT/'actual_integrated_second_two_primitive_canonical_readback.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
