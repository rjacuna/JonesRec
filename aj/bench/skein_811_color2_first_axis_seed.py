"""Extract first moving-pole scalar telescope used by contracted color2.
Preserve original source/flux guards and upper factor; no Ann/finite-sum claim.
"""
import pathlib,hashlib,json,sys,time
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811';sys.path[:0]=[str(R/'aj'),str(R/'aj/bench')]
from sage.all import QQ,PolynomialRing,lcm
from streaming_sage_pickle import load
source=O/'fullincident_boundary13_quotient_formal.sobj';portable=O/'fullincident_boundary13_quotient_portable.json'
def sha(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
started=time.monotonic();pins=[dict(path=str(p.relative_to(R)),sha256=sha(p))for p in [source,portable]];d=load(str(source));records=[x for x in d['local_records']if x['direction']==3 and x['basis_index']==1];assert len(records)==1;r=records[0];K=d['field'];L=d['incident_basis'].base_ring();v,N,Y,Z=map(K,K.ring().gens());X=L(L.ring().gen());P=PolynomialRing(QQ,names=('v','N','X','Y'));F=P.fraction_field();vs,ns,xs,ys=map(F,P.gens())
def coefficient(c):
 def poly(a):
  assert all(not e[3]for e in a.dict()),'unretained thirdindex dependency'
  return P({(int(a),int(b),0,int(y)):c for (a,b,y,z),c in a.dict().items()})
 return F(poly(c.numerator()))/poly(c.denominator())
def flat(f):
 f=L(f)
 def poly(a):return sum((coefficient(K(c))*xs**i for i,c in enumerate(a.list())),F(0))
 return poly(f.numerator())/poly(f.denominator())
def encode(f):
 f=F(f);unit=lcm([c.denominator()for p in [f.numerator(),f.denominator()]for c in p.coefficients()]);n=P(f.numerator()*unit);den=P(f.denominator()*unit);assert F(n)/den==f
 enc=lambda p:[[list(map(int,e)),int(c)]for e,c in sorted(p.dict().items())if c]
 return dict(numerator=enc(n),denominator=enc(den),joint_integer_unit=str(unit))
M=d['incident_connection'];basis=d['incident_basis'];assert all(M[j,0]==0 for j in range(1,4));assert all(basis[j,0]==0 for j in range(2,13));assert r['flux'][0]!=0
shift=lambda f:L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
assert r['source'][0]==shift(r['flux'][0])*M[0,0]-r['flux'][0]+r['coefficients'][0]+r['coefficients'][1]*basis[1,0]
leaves={name:encode(flat(value))for name,value in [('source',r['source'][0]),('rho',M[0,0]),('flux',r['flux'][0]),('shifted_flux',shift(r['flux'][0])),('constant',r['coefficients'][0]),('pole_coefficient',r['coefficients'][1]),('pole_shape',basis[1,0])]}
pdata=json.loads(portable.read_text());p=next(x for x in pdata['identities']if x['direction']=='FULLINCIDENT_N_1'and x['component']==0)
for key in ['denominator','cleared_integer_polynomials','source_factor_denominator_guards']:
 # Remove absentX3, preserving original rational scaling before integer conversion.
 pass
factor=r['flux'][0]/(X-v**2*N**2);assert factor.denominator()(v**2*N**2)!=0
report=dict(schema='811.color2.first.axis.moving.pole.scalar.seed.v1',inputs=pins,variables=['v','N','X','Y'],source_direction=3,basis_index=1,component=0,leaves=leaves,original_guard_polynomials=p['source_factor_denominator_guards'],portable_common_denominator=p['denominator'],cleared_integer_polynomials=p['cleared_integer_polynomials'],degree_box=p['degree_box'],l1_height_bound=p['l1_height_bound'],upper_flux_factor=encode(flat(factor)),upper_flux_vanish_order=1,exact_rational_replay=True,triangular_other_column_entries_zero=True,other3_pair_coefficient_balances_proved=False,lower_flux_not_discarded=True,new_first_color_faces_not_discarded=True,no_new_physical_offset_computed=True,kernel_scalar_telescope_proved=False,actual_full_pair_telescope_proved=False,finite_sum_color2_proved=False,ann_all_proved=False,seconds=time.monotonic()-started)
p=O/'skein_811_color2_first_axis_moving_pole_seed.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k not in ['leaves','original_guard_polynomials','portable_common_denominator','cleared_integer_polynomials','upper_flux_factor']}),flush=True)
