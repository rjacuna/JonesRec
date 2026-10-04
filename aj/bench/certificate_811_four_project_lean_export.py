"""Export exact projection coefficients as integer circuits/factored denominators.
No coefficient identity is assumed by the Lean data. Run under memory_guard.
"""
import hashlib,json,math
from pathlib import Path
from sage.all import load,QQ
root=Path(__file__).resolve().parents[2];folder=root/'out/qholo/811_color2_moving_pole_consumer_root'
p=load(str(folder/'second_four_projection.sobj'));b=load(str(folder/'second_four_projection_boundaries.sobj'));r=load(str(folder/'second_four_projection_primitives.sobj'))
assert p['verified'] and b['verified'] and r['verified']
K=p['selected_row'].base_ring();P=K.ring();v,N,Z=P.gens()
factors=[v,N,v**2*N-1,v**2*N+1,v**3*N**2-1,v**3*N**2+1,v**4*N**2+1,Z,v*N-1,v*N+1,2*Z-1]
entries=list(p['selected_row'])+list(r['linear'])+list(r['reciprocal'])+list(b['lower44'])+list(b['upper44'])
assert len(entries)==306
specs=[];records=[]
def horner(poly,axis=0):
 if not poly:return ['int',0]
 if axis==3:return ['int',int(poly.constant_coefficient())]
 groups={}
 for ex,co in poly.dict().items():
  tail=list(ex);power=tail[axis];tail[axis]=0
  groups[power]=groups.get(power,P(0))+P({tuple(tail):co})
 powers=sorted(groups,reverse=True);last=powers[0];node=horner(groups[last],axis+1)
 for power in powers[1:]:
  node=['add',['mul',node,['pow',['var',axis],last-power]],horner(groups[power],axis+1)];last=power
 return ['mul',node,['pow',['var',axis],last]] if last else node
def evaluate(node):
 op=node[0]
 if op=='int':return P(node[1])
 if op=='var':return P.gen(node[1])
 if op=='add':return evaluate(node[1])+evaluate(node[2])
 if op=='mul':return evaluate(node[1])*evaluate(node[2])
 return evaluate(node[1])**node[2]
def lean(node):
 op=node[0]
 if op in ('int','var'):return f'(.{op} ({node[1]}))'
 if op=='pow':return f'(.pow {lean(node[1])} {node[2]})'
 return f'(.{op} {lean(node[1])} {lean(node[2])})'
for idx,g in enumerate(entries):
 den=g.denominator();fac=den.factor();exps=[0]*11
 for f,e in fac:
  exps[factors.index(f)]=int(e)
 num=P(g.numerator()/fac.unit());unit=math.lcm(*[int(QQ(c).denominator()) for c in num.coefficients()]) if num else 1
 num=P(num*unit);spec=(unit,tuple(exps))
 if spec not in specs:specs.append(spec)
 node=horner(num)
 assert evaluate(node)==num
 product=P(unit)
 for f,e in zip(factors,exps):product*=f**e
 assert K(evaluate(node))/product==g
 records.append({'index':idx,'denominator':specs.index(spec),'numerator':node})
name='K811Color2MovingPoleSecondProjectionData811';out=root/'lean/JonesRec/Skein'/name;out.mkdir(exist_ok=True)
header=f'''import JonesRec.Skein.K811Color2MovingPoleSecondProjectionGuards811
import JonesRec.Recon.PolynomialCircuit
namespace JonesRec.Skein.{name}
open Recon.PolynomialCircuit K811Color2MovingPoleSecondProjectionGuards811
open scoped BigOperators
noncomputable section
variable {{K : Type*}} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 20000
'''
s=header
for i,(unit,exps) in enumerate(specs):
 s+=f'''def powers{i} : Fin 11 → ℕ := ![{','.join(map(str,exps))}]
def denominator{i} (v N Z : K) : K := ({unit} : K)*(∏ a : Fin 11, factors v N Z a ^ powers{i} a)
theorem denominator{i}_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator{i} v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers{i} ({unit} : K) (by norm_num)
'''
s+='end\nend JonesRec.Skein.'+name+'\n';(out/'Denominators.lean').write_text(s)
modules=['Denominators']
for start in range(0,306,24):
 mod=f'Batch{start//24}';modules.append(mod)
 s=f'import JonesRec.Skein.{name}.Denominators\nnamespace JonesRec.Skein.{name}\nopen Recon.PolynomialCircuit\nnoncomputable section\nvariable {{K : Type*}} [Field K] [Algebra ℚ K]\nset_option maxRecDepth 20000\n'
 for rec in records[start:start+24]:
  i=rec['index'];d=rec['denominator']
  s+=f'def numerator{i} : Expr 3 := {lean(rec["numerator"])}\ndef coefficient{i} (v N Z : K) : K := eval ![v,N,Z] numerator{i}/denominator{d} v N Z\n'
 s+='end\nend JonesRec.Skein.'+name+'\n';(out/(mod+'.lean')).write_text(s)
bank_ranges={'selectedRow':(0,130),'linearRow':(130,174),'reciprocalRow':(174,218),'lowerRow':(218,262),'upperRow':(262,306)}
assembly='\n'.join(f'import JonesRec.Skein.{name}.{m}' for m in modules)+'\n'
assembly+=f'namespace JonesRec.Skein.{name}\nnoncomputable section\nvariable {{K : Type*}} [Field K] [Algebra ℚ K]\n'
for label,(lo,hi) in bank_ranges.items():
 assembly+=f'def {label} (v N Z : K) : Fin {hi-lo} → K := !['+','.join(f'coefficient{i} v N Z' for i in range(lo,hi))+']\n'
assembly+='#print axioms denominator0_ne\n#print axioms denominator'+str(len(specs)-1)+'_ne\nend\nend JonesRec.Skein.'+name+'\n'
(out.parent/(name+'.lean')).write_text(assembly)
manifest={'entries':306,'denominators':len(specs),'bank_ranges':{'selected':[0,130],'linear':[130,174],'reciprocal':[174,218],'lower':[218,262],'upper':[262,306]},'exact_export_readbacks':306,'kernel_coefficient_identities_proved':False,'inputs':{f:hashlib.sha256((folder/f).read_bytes()).hexdigest() for f in ['second_four_projection.sobj','second_four_projection_boundaries.sobj','second_four_projection_primitives.sobj']},'modules':modules}
(folder/'second_projection_lean_export.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:val for k,val in manifest.items() if k not in ['inputs','modules']}),flush=True)
