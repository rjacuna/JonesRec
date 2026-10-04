import sys,pathlib,json,re
sys.path.insert(0,'aj/bench')
from certificate_811_physical_second_primitive_top_lean import parse
from fractions import Fraction
R=pathlib.Path.cwd();O=R/'out/holonomic_source/parallel_811';c=int(sys.argv[1]);m=f'K811PhysicalTerminalQuotient{c:02d}';d=json.loads((O/'actual_physical_e0_second_terminal_coefficient12_common.json').read_text());r=next(x for x in d['original_role_sums36']if x['column']==c and x['role']=='quotient');co=json.loads((O/'actual_physical_e0_second_terminal_coefficient12.json').read_text())['comparisons12'][c]
def at(p):
 z={}
 for e,v in p.items(): t=(e[0],e[1]+2*e[2],e[3]);z[t]=z.get(t,0)+v
 return {e:v for e,v in z.items()if v}
polys={}
for k,t in enumerate(r['terms']):
 polys[f'Pn{k}']=at(parse(co['original_sparse_products'][t['original_product_index']]['reduced_generic_fraction']['numerator']))
 polys[f'multiplier{k}']=at(parse(d['integer_polynomial_catalog'][t['common_quotient']]))
for n,key in [('targetN','target_numerator'),('targetMultiplier','target_quotient')]:polys[n]=at(parse(d['integer_polynomial_catalog'][r[key]]))
def bal(xs,op):
 if not xs:return '(.int 0)'
 if len(xs)==1:return xs[0]
 k=len(xs)//2;return f'(.{op} {bal(xs[:k],op)} {bal(xs[k:],op)})'
def term(e,v):
 assert v.denominator==1
 fs=[]if v==1 else [f'(.int ({v.numerator}))']
 for i,k in enumerate(e):
  if k:fs.append(f'(.var {i})'if k==1 else f'(.pow (.var {i}) {k})')
 out=fs[0]if fs else '(.int 1)'
 for x in fs[1:]:out=f'(.mul {out} {x})'
 return out
def circ(p):
 ts=[term(e,v)for e,v in sorted(p.items())];return bal([bal(ts[i:i+16],'add')for i in range(0,len(ts),16)],'add')
# Mirror source sum association (left associative); polynomial definitions mirror 16term balanced chunks.
products=[f'(.mul packedPn{k} packedmultiplier{k})'for k in range(len(r['terms']))];s=products[0]
for x in products[1:]:s=f'(.add {s} {x})'
expr=f'(.add {s} (.mul (.int (-1)) (.mul packedtargetN packedtargetMultiplier)))'
mass=lambda p:sum(abs(v.numerator)for v in p.values());deg=lambda p,i:max((e[i]for e in p),default=0)
bound=sum(mass(polys[f'Pn{k}'])*mass(polys[f'multiplier{k}'])for k in range(len(products)))+mass(polys['targetN'])*mass(polys['targetMultiplier']);L=1+max(deg(polys[a],i)+deg(polys[b],i)for a,b in [(f'Pn{k}',f'multiplier{k}')for k in range(len(products))]+[('targetN','targetMultiplier')]for i in range(3));base=2**(bound.bit_length()+20)
lines=[f'import JonesRec.Skein.{m}Data',f'namespace JonesRec.Skein.{m}','noncomputable section']
for n,p in polys.items():lines.append(f'def packed{n} : Recon.PolynomialCircuit.Expr 3 := {circ(p)}')
lines +=[f'def packedNumerator : Recon.PolynomialCircuit.Expr 3 := {expr}',f'theorem packedNumerator_zero {{K : Type*}} [CommRing K] (xs : Fin 3 → K) : Recon.PolynomialCircuit.eval xs packedNumerator = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound packedNumerator {L} {base} [{base}] 0 (by decide +kernel) xs','#print axioms packedNumerator_zero']
ev=lambda n:f'({n} v N (N^2) Z)';ss=' + '.join(ev(f'Pn{k}')+'*'+ev(f'multiplier{k}')for k in range(len(products)))
lines +=[f'theorem numerator_sum {{K : Type*}} [Field K] [Algebra ℚ K] (v N Z : K) : {ss} = {ev("targetN")}*{ev("targetMultiplier")} := by','  apply sub_eq_zero.mp','  have h := packedNumerator_zero ![v,N,Z]']
# source def names from existing final source simp list
p=R/f'lean/JonesRec/Skein/{m}.lean';src=p.read_text();start=src.index('  congr 1\n',src.index('theorem source_role'));end=src.index('#print axioms source_role',start);defs=re.search(r'simp only \[(.*)\] <;> ring',src[start:end])[1]
lines +=['  simpa only [packedNumerator,'+','.join('packed'+n for n in polys)+','+defs+',Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one,neg_one_mul,sub_eq_add_neg] using h','#print axioms numerator_sum','end',f'end JonesRec.Skein.{m}']
q=p.with_name(m+'Numerator.lean');q.write_text('\n'.join(lines)+'\n');src=src[:start]+'  exact congrArg (fun x : K => x / commonD v N (N^2) Z) (numerator_sum v N Z)\n'+src[end:]
# Pull guards into their own module, leaving source role skinny.
a=src.index('theorem commonD_ne');b=src.index('theorem source_role');prefix=src[:a];g=p.with_name(m+'FinalGuards.lean');g.write_text(prefix+src[a:b]+'end\nend JonesRec.Skein.'+m+'\n');src=src[:a]+src[b:];src=f'import JonesRec.Skein.{m}FinalGuards\nimport JonesRec.Skein.{m}Numerator\n'+src;p.write_text(src)
print(json.dumps(dict(column=c,L=L,base_bits=base.bit_length(),modules=[m+'FinalGuards',m+'Numerator',m])))
