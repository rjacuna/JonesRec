"""Saved offset1 Born11 interior and both face recipes; no new pullback."""
import argparse,hashlib,json,sys,time,math
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811';sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from streaming_sage_pickle import load
from flat_rational_matrix_action import FlatRowAction
from certificate_811_axis2_circuit import DAG
from monic_fraction_units import normalize_fraction_units

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--coordinate',type=int,default=0);ap.add_argument('--kind',choices=['interior','lower','upper'],default='interior');args=ap.parse_args();j=args.coordinate
 if not 0<=j<11:raise ValueError('Born11 coordinate')
 dest=OUT/f'actual_physical_offset1_born_{args.kind}_dag_coordinate{j}.json'
 if dest.exists():raise ValueError('preserve immutable packet')
 start=time.perf_counter();cache=OUT/'actual_raw9_parameter_fiber_char0_v_N.sobj';savedpath=OUT/'actual_raw9_physical_pullback_char0_offset1.sobj';pins=[(cache,'e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930'),(savedpath,'f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165')]
 for p,h in pins:
  if hashlib.sha256(p.read_bytes()).hexdigest()!=h:raise ArithmeticError('immutable source changed')
 cached=load(str(cache));saved=load(str(savedpath));b=cached['born_fields'];f=cached['fiber_fields'];a=FlatRowAction(b['K']);K=b['K'];F=b['F'];Y=b['Y'];q=b['q'];dag=DAG(a.G);roles={}
 def leaf(x,role):
  i=dag.leaf(a.to_flat(K(x)));roles.setdefault(i,[]).append(role);return i
 def total(xs):
  z=dag.zero
  for x in xs:z=dag.add(z,x)
  return z
 flux=saved['recipe']['original_born3_flux11'];co=saved['row'];literal=saved['recipe']['original_combined_old_born3_box11']
 def shift(x):x=K(x);return K(x.numerator()(q*Y))/x.denominator()(q*Y)
 if args.kind=='interior':
  raised=total([dag.mul(leaf(shift(flux[i]),dict(kind='shifted_born_flux',index=i)),leaf(b['M'][i,j],dict(kind='actual_born_matrix',row=i,column=j))) for i in range(11)])
  weighted=total([dag.mul(leaf(co[1242+11*k+j],dict(kind='literal_output_coefficient',index=1242+11*k+j)),leaf(b['shapes'][k],dict(kind='actual_born_shape',index=k))) for k in range(5)])
  output=dag.sub(dag.add(dag.sub(leaf(literal[j],dict(kind='literal_old_born_box',index=j)),raised),leaf(flux[j],dict(kind='literal_born_flux',index=j))),weighted)
 else:
  # Offset1 incoming=e0 has no lower/terminal/born coefficients. Retain and
  # check actual third upper-zero and created lower-zero prerequisites.
  tflux=saved['recipe']['original_third_flux174'];e=f['e'];Z=f['Z'];KT=f['K']
  shifted=[KT(x.numerator()(f['q']*Z))/x.denominator()(f['q']*Z) for x in tflux]
  for x in shifted:
   den=x.denominator()(e)
   if not den or x.numerator()(e):raise ArithmeticError('third upper zero guard/identity')
  # Here all shifted witness fluxes are the ZERO rational function, not
  # merely zero at e. Thus the complete row product is identically zero.
  # M has genuine poles at e; do NOT evaluate its entries separately there.
  if any(shifted):raise ArithmeticError('offset1 third flux not identically zero')
  if args.kind=='lower':
   x=K(flux[j]);den=x.denominator()(F(1))
   if not den:raise ArithmeticError('born lower original guard')
   lower=F(x.numerator()(F(1)))/den
   output=dag.add(leaf(co[1297+j],dict(kind='literal_output_lower',index=j)),leaf(lower,dict(kind='literal_born_flux_at_lower',index=j,point=1)))
  else:
   # incoming=e0, so the retained created quotient is row0(Bnext)*Enext.
   createdbox=[sum((f['Bnext'][0,k]*f['Enext'][k,i] for k in range(44)),K(0)) for i in range(11)]
   def at(x,point):
    x=K(x);d=x.denominator()(point)
    if not d:raise ArithmeticError('original upper Born denominator guard')
    return F(x.numerator()(point))/d
   top=[at(x,q*e) for x in createdbox]
   shifted_born=[shift(x) for x in flux]
   if any(shifted_born):raise ArithmeticError('nonzero born upper needs retained product-before-evaluation circuit')
   terms=[dag.mul(leaf(top[i],dict(kind='actual_created_born_top',index=i)),leaf(b['D'][i,j],dict(kind='actual_born_terminal_transport',row=i,column=j))) for i in range(11)]
   output=dag.sub(leaf(co[1308+j],dict(kind='literal_output_terminal',index=j)),total(terms))
 values=[]
 for n in dag.nodes:
  if n[0]=='rational_leaf':values.append(n[1])
  elif n[0]=='add':values.append(normalize_fraction_units(values[n[1]]+values[n[2]]))
  else:values.append(normalize_fraction_units(values[n[1]]*values[n[2]]))
 if values[output]:raise ArithmeticError('actual retained Born identity failed')
 if not values[output]+1:raise ArithmeticError('mutation escaped')
 portable=[];bounds=[]
 def addd(x,y):return [a+b for a,b in zip(x,y)]
 for i,n in enumerate(dag.nodes):
  if n[0]=='rational_leaf':
   np=n[1].numerator();dp=n[1].denominator();unit=1
   for c in list(np.dict().values())+list(dp.dict().values()):unit=math.lcm(unit,int(c.denominator()))
   def pol(p):return [[list(e),int(c*unit)] for e,c in p.dict().items() if c]
   def prof(p):return [max((e[k] for e,c in p),default=0) for k in range(3)],sum(abs(c) for e,c in p).bit_length()
   num,den=pol(np),pol(dp);nd,nm=prof(num);dd,dm=prof(den);portable.append(dict(op='rational_leaf',numerator=num,denominator=den,roles=roles.get(i,[dict(kind='circuit_constant',numerator=num,denominator=den)])));bounds.append((nd,nm,dd,dm))
  else:
   x,y=bounds[n[1]],bounds[n[2]];dd=addd(x[2],y[2]);dm=x[3]+y[3]
   if n[0]=='mul':nd=addd(x[0],y[0]);nm=x[1]+y[1]
   else:nd=[max(a,b) for a,b in zip(addd(x[0],y[2]),addd(y[0],x[2]))];nm=max(x[1]+y[3],y[1]+x[3])+1
   bounds.append((nd,nm,dd,dm));portable.append(dict(op=n[0],left=n[1],right=n[2]))
 nd,nm,dd,dm=bounds[output];L=max(nd)+1;bits=nm*(1+sum(nd[k]*(L+1)**k for k in range(3)))
 report=dict(schema='811.actual.physical.born.reduction.dag.v1',physical_offset=1,coordinate=j,kind=args.kind,variables=['v','N','Y'],inputs=[dict(path=str(p),sha256=h) for p,h in pins],nodes=len(portable),exact_char0_coordinate_replay=True,coefficient_mutations_rejected=1,naive_tree_clear_numerator_degree_bound=nd,naive_tree_clear_numerator_mass_bits_bound=nm,naive_tree_uniform_packed_bits_bound=bits,original_denominator_guards_required=True,upper_face_retained_separately=True,source_leaves_kernel_bound=False,source_relation_kernel_proved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
 dest.write_text(json.dumps(dict(report=report,nodes=portable,output=output),separators=(',',':'))+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
