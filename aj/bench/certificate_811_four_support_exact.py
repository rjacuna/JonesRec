import runpy,re,json
from sage.all import vector,PolynomialRing
D=runpy.run_path('aj/bench/certificate_811_head_residue_exact.py');globals().update({k:v for k,v in D.items() if not k.startswith('__')})
def weights(a,den):
 s=1/v**2
 return vector(F,[(a[2]+2*s*a[3])/(den*v**4),a[3]/(den*v**4),0,(a[1]+2*s*a[2]+3*s*s*a[3])/(den*v**4),(a[0]+s*a[1]+s*s*a[2]+s**3*a[3])/(den*v**4)])
zero=vector(F,[0]*5);cw=[]
for i in range(15):
 src=(base/'Skein/K811Color2MovingPoleBornCubic811.lean').read_text()
 terms=re.search(r'def coefficients'+str(i)+r' .*? :=\s*!\[([^\]]+)\]',src).group(1).split(',')
 a=[F(sage_eval(t,locals={'v':v,'N':N})) for t in terms]
 den=(u-x)*N**2*v*(v**2-1)**2*expr('Skein/K811Color2MovingPoleBornCubic811.lean','colorDenominator'+str(i),0)
 cw.append(weights(a,den))
rank0=retain([cw[0],cw[1],cw[2],zero,cw[3],cw[4],cw[5],cw[6],cw[7],zero,cw[8],cw[9],zero])
rank1=retain([zero,zero,zero,zero,zero,cw[10],zero,cw[11],cw[12],zero,zero,cw[13],cw[14]])
nums=[[0,v**2,-v**4,0],[-v**4*N**2,v**6*N**2+v**2,-v**4,0],[-1,v**2+1,-v**2,0],[0,-v**6*N**2*(v**2*N**2-1),v**4*(v**2*N**2-1),0],[-v**2*N**2,v**6*N**4+1,-v**4*N**2,0]]
den=[u-x,(u-x)*v**4*N**2,u-x,(u-x)*(v**6*N**4-1),(u-x)*N**2*v**2]
a=[weights(n,d) for n,d in zip(nums,den)]
inc=[[a[0],a[1],-a[3],(x-1/u)*a[3],zero,zero,zero,zero,zero,zero], [zero,zero,a[4],zero,zero,zero,zero,zero,zero,zero], [zero,zero,zero,a[4],zero,zero,zero,zero,zero,zero], [zero,zero,zero,zero,a[0],a[1],zero,-a[3],(x-1/u)*a[3],zero], [zero,zero,zero,zero,a[0],zero,a[2],-a[3],zero,(x-1/v**2)*a[3]], [zero]*7+[a[4],zero,zero], [zero]*8+[a[4],zero], [zero]*9+[a[4]]]
mat=[rank0,*[a+[zero] for a in inc[:3]],rank1,*[a+[zero] for a in inc[3:]], [zero]*10+[a[4]]]
corew=[sum((r[i]*mat[i][j] for i in range(11)),zero) for j in range(11)]
print('core weights ready',flush=True)
linear=[]
for i in range(13):
 num=expr(co,'coefficientNumerator'+str(i),1)-expr(co,'coefficientNumerator'+str(i),0)
 den=expr(co,'coefficientDenominator'+str(i),0)-expr(co,'coefficientDenominator'+str(i),1)
 linear.append(num/den if num else F(0))
rl=retain(linear);rp=[-v*t for t in rl];rp[10]+=v**2*N**2*(v**2-1)/(v**6*N**4-1)
const=[c*t for t in rp];mixed=[p*t+p*v*b/(u-1/u) for t,b in zip(rp,retain(D['a']))]
# D['a'] is the saved numerator-at-u divided by slope from the first script.
S=PolynomialRing(F,'Z');L=S.fraction_field();Z=L.gen();pp=1/u;ss=1/v**2
keep=list(map(int,re.search(r'def originalKeep130.*?!\[([^\]]+)\]',(base/'Holonomic/ThirdSourceMoments811.lean').read_text(),re.S).group(1).replace('\n','').split(',')))
def multiply(w):return [w[0]+pp*w[1],w[1],pp*w[0]+pp**2*w[1]+pp/(pp-ss)*w[3]+pp/(pp-ss)**2*w[4],-ss/(pp-ss)*w[3]-pp/(pp-ss)**2*w[4],-ss/(pp-ss)*w[4]]
def divide(w):return [w[1],0,w[0]+pp*w[1]+w[3]/(pp-ss)+w[4]/(pp-ss)**2,-w[3]/(pp-ss)-w[4]/(pp-ss)**2,-w[4]/(pp-ss)]
miss=[]
ambient_coefficients=[L(0)]*176
for j,w in enumerate(corew):
 q=[-w[1],0,w[2]/(x-pp),w[3]/(x-ss)+w[4]/(x-ss)**2,w[4]/(x-ss)]
 reg=-v**3/((u-x)*(v**2-1)**2);res=v*(u*Z-1)/((u-x)*Z*(v**2-1)**2)
 h=[-(u-x)*(v**2-1)**2/v**3*t for t in multiply([reg*a+res*b for a,b in zip(w,q)])]
 amp=(x-Z)/(Z*(v**6*N**4-1)*u)
 t=[amp*a+b for a,b in zip(divide(w),w)]
 for d in range(4):
  ws=list(h if d<2 else t);ws[0]+=const[j]+r[j]/(u-x);ws[2]+=mixed[j]
  assert ws[1]==0
  for sh,coeff in enumerate([ws[0],ws[2],ws[3],ws[4]]):
   coord=44*sh+4*j+d
   ambient_coefficients[coord]=L(coeff)
   if coord not in keep and coeff:
    miss.append(coord)
    print(json.dumps({'omitted_nonzero':coord,'shape':sh,'j':j,'d':d}),flush=True)
print(json.dumps({'omitted_count':46,'nonzero_count':len(miss),'nonzero':miss}),flush=True)
