"""Factor original first-axis moving-pole guard leaves, preserving units.
This produces original denominator identities for actual guard proofs; neither
nonvanishing after actual indexing nor a source telescope is asserted.
"""
from pathlib import Path
import hashlib,json,time
from sage.all import QQ,PolynomialRing
R=Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811';p=O/'fullincident_boundary13_quotient_portable.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22'
s=json.loads(raw);P=PolynomialRing(QQ,names=('v','N','X','Y'));factors=[];index={};rows=[]
def enc(f):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())]for e,c in sorted(f.dict().items())if c]
def decode(a):
 assert all(len(e)==5 and e[4]==0 for e,n,d in a)
 return P({tuple(e[:4]):QQ(n)/QQ(d)for e,n,d in a})
for component in [1,2,3]:
 item=s['identities'][56+component];assert item['direction']=='FULLINCIDENT_N_1'and item['component']==component
 collections=[('original',item['source_factor_denominator_original_guards']),('denominator',[t['denominator']for t in item['original_rational_terms']]),('common',[item['denominator']])]
 for kind,collection in collections:
  for j,a in enumerate(collection):
   f=decode(a);fac=f.factor();unit=QQ(fac.unit());assert unit!=0;parts=[];result=P(unit)
   for g,k in fac:
    key=repr(enc(g))
    if key not in index:index[key]=len(factors);factors.append(enc(g))
    parts.append([index[key],int(k)]);result*=g**k
   assert result==f
   rows.append(dict(component=component,kind=kind,address=j,original=enc(f),unit=[str(unit.numerator()),str(unit.denominator())],factors=parts))
out=O/'skein_811_color2_first_axis_all_guard_factors.json';assert not out.exists();d=dict(schema='811.color2.first.axis.original.guard.factors.v1',source_sha256=hashlib.sha256(raw).hexdigest(),variables=['v','N','X','Y'],factor_leaves=factors,original_guard_rows=rows,exact_factor_replay=True,actual_factor_nonzero_proved=False,kernel_factor_bindings_proved=False,actual_vector_telescope_proved=False,ann_all_proved=False);out.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(dict(path=str(out),guards=len(rows),factors=len(factors),sha256=hashlib.sha256(out.read_bytes()).hexdigest(),factor_leaves=factors)))
