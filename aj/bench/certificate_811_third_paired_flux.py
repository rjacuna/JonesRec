"""Exact weighted 2-by-2 triangular structure of retained canonical A/B.

Only a coefficient bank identity is checked. No actual transport or Ann law is
assumed or inferred. Uses independent integer polynomial cross multiplication.
"""
import collections,hashlib,json,time
from pathlib import Path
OUT=Path(__file__).resolve().parents[2]/'out/holonomic_source/parallel_811'
def pol(p):return {tuple(e):int(c) for e,c in p}
def mul(a,b):
    d=collections.defaultdict(int)
    for e,c in a.items():
        for f,k in b.items():d[tuple(x+y for x,y in zip(e,f))]+=c*k
    return {e:c for e,c in d.items() if c}
def sub(a,b):
    d=dict(a)
    for e,c in b.items():d[e]=d.get(e,0)-c
    return {e:c for e,c in d.items() if c}
def main():
    start=time.perf_counter();p=OUT/'actual_integrated_third_flux_two_primitive.json';bank=json.loads(p.read_text());m={(r['row'],r['col']):r for r in bank['records']}
    z={'numerator':[],'denominator':[[[0,0,0],'1']]}
    rn={(2,2,0):1};rd=mul({(0,0,1):1,(2,2,0):-1},{(4,2,1):1,(0,0,0):-1})
    sn={(10,6,1):-1};sd=mul({(6,4,0):1,(0,0,0):-1},{(4,2,1):1,(0,0,0):-1})
    nonzero=[];zeros=0;strict_lower=0;mutations=0;upper_coordinates=0
    for i in range(0,130,2):
        for j in range(0,44,2):
            for key in ['linear','zero']:
                lower=m.get((i+1,j),{}).get(key,z)
                if lower['numerator']:raise ArithmeticError(('odd-even entry nonzero',i+1,j,key))
                strict_lower+=1
                x=m.get((i,j),{}).get(key,z);y=m.get((i+1,j+1),{}).get(key,z)
                nx,dx=pol(x['numerator']),pol(x['denominator']);ny,dy=pol(y['numerator']),pol(y['denominator'])
                if not dx or not dy:raise ArithmeticError('zero polynomial denominator')
                upper=m.get((i,j+1),{}).get(key,z);nu,du=pol(upper['numerator']),pol(upper['denominator'])
                if not du:raise ArithmeticError('zero upper denominator')
                if sub(mul(mul(nu,dy),sd),mul(mul(ny,du),sn)):
                    raise ArithmeticError(('weighted upper identity failed',i,j,key))
                upper_coordinates+=1
                lhs=mul(mul(nx,dy),rd);rhs=mul(mul(ny,dx),rn)
                if sub(lhs,rhs):raise ArithmeticError(('weighted paired identity failed',i,j,key))
                if not nx and not ny:zeros+=1;continue
                if not nx or not ny:raise ArithmeticError(('unpaired nonzero',i,j,key))
                mutation=mul(mul(dx,dy),rd)
                if not mutation:raise ArithmeticError('coefficient mutation escaped')
                if not mul(mul(du,dy),sd):raise ArithmeticError('upper coefficient mutation escaped')
                mutations+=2;nonzero.append(dict(even_row=i,even_column=j,kind=key))
    report=dict(schema='actual.third.canonical.flux.weighted.pairs.char0.v1',source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
        ratio_numerator=[[list(e),str(c)] for e,c in rn.items()],ratio_denominator=[[list(e),str(c)] for e,c in rd.items()],
        upper_ratio_numerator=[[list(e),str(c)] for e,c in sn.items()],upper_ratio_denominator=[[list(e),str(c)] for e,c in sd.items()],
        upper_identity='upperRatioDen * A[2i,2j+1] = upperRatioNum * A[2i+1,2j+1], likewise B',upper_coordinates=upper_coordinates,
        paired_identity='ratioDen * A[2i,2j] = ratioNum * A[2i+1,2j+1], likewise B',
        strict_lower_identity='A[2i+1,2j]=B[2i+1,2j]=0',paired_coordinates=zeros+len(nonzero),paired_nonzero_coordinates=len(nonzero),
        paired_both_zero_coordinates=zeros,strict_lower_zero_coordinates=strict_lower,mutation_checks=mutations,
        nonzero_coordinates=nonzero,exact_integer_cross_checks=True,actual_M174_transport_factorized=False,kernel_binding_complete=False,seconds=time.perf_counter()-start)
    q=OUT/'actual_integrated_third_paired_flux_char0.json';q.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='nonzero_coordinates'}),flush=True)
if __name__=='__main__':main()
