"""Fixed raw Ahat in all seven actual born-axis source strata.

Aggregates t in1..r inside each baseline's own unborn box. The numeric replay
retains separate nonzero strata and is diagnostic. Portable finite recipes
bind every target contribution to original raw coefficient rows and actual
source identities; no fake free-volume padding or annihilation premise.
"""
import argparse,hashlib,json,sys,time
from functools import lru_cache
from itertools import combinations,product
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector
from certificate_811_local import OUT
from certificate_811_network import evaluator

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',nargs='+',type=int,default=[2,3]);ap.add_argument('--prime',type=int,default=1000003);ap.add_argument('--v',type=int,default=4);args=ap.parse_args();start=time.perf_counter();F=GF(args.prime);v=F(args.v);net=load(str(OUT/'network_flat_state.sobj'));bm=load(str(OUT/'actual_boundary_source_modules.sobj'));modules=bm['birth_modules'];locals=net['vertex_transports'];alphas=[2,-1,2,-3];incidents=[(0,),(0,1),(1,2),(2,)];actual,Z,top=evaluator(v,include_channels=True);rawpath=ROOT/'out/qholo/8_11_ahat.json';raw=json.loads(rawpath.read_text())['coefficients'];order=max(b for b,j,e,c in raw);q=v**(-2);qe={e:q**e for b,j,e,c in raw};reports=[]
    @lru_cache(None)
    def qi(m):return (v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fac(m):return prod((qi(j) for j in range(1,m+1)),start=F(1))
    def h(n,k):return F(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
    def scale(n):return v**(-2*n*(n+2))/qi(n+1)
    def top0(a,n,ks):return F(-1)**(a*(n+1))*v**(a*(n+1)*(n+2))*qi(2*n+3)*prod((fac(n+1+k)/fac(n+1-k) for k in ks),start=F(1))
    def sourcepoint(n,ks):return scale(n)*prod((h(n,k) for k in ks),start=F(1))*prod((Z(a,n,tuple(ks[k] for k in edges)) for a,edges in zip(alphas,incidents)),start=F(1))
    def tensor(xs):
        out=xs[0]
        for x in xs[1:]:out=out.tensor_product(x)
        return out
    def evalf(f,n,ks):
        xs=[v,v**n]+[v**k for k in ks];den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('actual stratified source coefficient guard failed')
        return F(f.numerator().change_ring(F)(*xs))/den
    @lru_cache(None)
    def tail(a,edges,S,n,ks,ts,r):
        ans=F(0)
        for s in range(max(ts[k] for k in edges if k in S),r+1):
            term=F(-1)**(a*(s-1))*v**(a*(s*s+s-2)+2*n*a*(s-1))*qi(2*n+2*s+1)/qi(2*n+3)
            for k in edges:
                if k in S:term*=prod((qi(2*n+i) for i in range(3,s+ts[k]+1)),start=F(1))/fac(s-ts[k])
                else:term*=prod((qi(n+i+ks[k])/qi(n+i-ks[k]) for i in range(2,s+1)),start=F(1))
            ans+=term
        return ans
    def atom(module,n,ks):
        S=set(module['born_axes']);out=vector(F,[1]);U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2
        for a,edges,forced in zip(alphas,incidents,module['vertex_forced_top']):
            old=[ks[k] for k in edges if k not in S];vals=[top0(a,n,old)] if forced else [Z(a,n,tuple(old)),top0(a,n,old)];out=vector(F,[x*y for x in out for y in vals])
        return out*scale(n)*U**len(S)*prod((h(n,ks[k]) for k in module['unborn_axes']),start=F(1))
    for n in args.colors:
        weights=[F(0)]*(order+1);Qj={j:q**(n*j) for b,j,e,c in raw}
        for b,j,e,c in raw:weights[b]+=F(c)*qe[e]*Qj[j]
        strata=[];old=sum((sum((weights[r]*sourcepoint(n+r,list(ks)) for r in range(order+1)),F(0)) for ks in product(range(n+1),repeat=3)),F(0))
        for module in modules:
            S=tuple(module['born_axes']);oldaxes=module['unborn_axes'];summed=F(0);direct=F(0);coefficient_rows=[];birth_terms=0
            for oldvals in product(range(n+1),repeat=len(oldaxes)):
                ks=[0,0,0]
                for k,value in zip(oldaxes,oldvals):ks[k]=value
                baseline=atom(module,n,ks);targetrow=vector(F,module['dimension']);pointdirect=F(0);color=matrix.identity(F,module['dimension'])
                for r in range(1,order+1):
                    factors=[matrix.identity(F,1) if forced else vertex[-1].apply_map(lambda f:evalf(f,n+r-1,ks)).change_ring(F) for forced,vertex in zip(module['vertex_forced_top'],locals)];color=tensor(factors)*color
                    common=v**(-4*n*r-2*r*r-4*r)*qi(n+1)/qi(n+r+1)
                    for k in oldaxes:common*=prod((qi(n+i-ks[k])/qi(n+i+ks[k]+1) for i in range(1,r+1)),start=F(1))
                    bornsum=F(0)
                    for tvals in product(range(1,r+1),repeat=len(S)):
                        ts=[0,0,0]
                        for k,value in zip(S,tvals):ts[k]=value
                        factor=F(1)
                        for k in S:factor*=F(-1)**(ts[k]-1)*fac(r-ts[k])/prod((qi(n+i)**2 for i in range(2,ts[k]+1)),start=F(1))/prod((qi(2*n+i) for i in range(3,r+ts[k]+2)),start=F(1))
                        for a,edges,forced in zip(alphas,incidents,module['vertex_forced_top']):
                            if forced:factor*=tail(a,edges,S,n,tuple(ks),tuple(ts),r)
                        bornsum+=factor;new=[n+ts[k] if k in S else ks[k] for k in range(3)];pointdirect+=weights[r]*sourcepoint(n+r,new);birth_terms+=1
                    targetrow+=weights[r]*common*bornsum*color.row(0)
                reconstructed=targetrow.dot_product(baseline)
                if reconstructed!=pointdirect:raise ArithmeticError('raw Ahat birth baseline target row mismatch')
                summed+=reconstructed;direct+=pointdirect;coefficient_rows.append(dict(unborn_indices=list(oldvals),target_coefficients=list(map(int,targetrow)),actual_baseline_state=list(map(int,baseline)),source_target_contraction=int(reconstructed)))
            strata.append(dict(born_axes=list(S),unborn_axes=oldaxes,dimension=module['dimension'],raw_target_sum=int(summed),source_point_count=birth_terms,independent_direct_source_sum=int(direct),target_rows=coefficient_rows));print(json.dumps(dict(phase='raw_target_actual_stratum',n=n,born_axes=S,source_point_count=birth_terms,raw_target_sum=int(summed),seconds=time.perf_counter()-start)),flush=True)
        total=old+sum((F(s['raw_target_sum']) for s in strata),F(0));residual=sum((weights[r]*actual(n+r) for r in range(order+1)),F(0))
        if total!=residual or residual:raise ArithmeticError('fixed raw target all-stratum assembly mismatch')
        reports.append(dict(n=n,raw_coefficients=list(map(int,weights)),old_cube_volume_target=int(old),birth_strata=strata,assembled_target=int(total),independent_full_source_target=int(residual)))
    recipe=dict(schema='actual.raw.target.strata.v1',operator=dict(path='out/qholo/8_11_ahat.json',sha256=hashlib.sha256(rawpath.read_bytes()).hexdigest(),raw_rows=len(raw),coefficient_definition='a_r(v,N)=sum_[r,j,e,c] c*v^(-2e)*N^(-2j)',no_content_division=True),source_atoms='actual_boundary_source_modules.json',old_cube='all ki<=n; use actual full-source ordered color matrix readout, or firstquotient52 with its lower8 correction',birth_coefficient='sum_r=1..13 a_r * scale(n+r)/scale(n) * product_unborn H(n+r,ki)/H(n,ki) * sum_all_ti=1..r product_born H(n+r,n+ti)/bornH(n) * product_forced finiteBornChannelRatio * row0(reverse ordered color transports of unforced vertices)',strata=[dict(born_axes=m['born_axes'],unborn_axes=m['unborn_axes'],dimension=m['dimension'],domain='each unborn ki<=n; each born ti in1..r; r in1..13',tail_start='max of incident born ti',tail_end='r',source_guards='all unborn ki<=n retained before bounded-tail specialization; all original denominator guards retained') for m in modules],disjoint_cover='membership of S is exactly {i:ki>n}; seven nonempty subsets disjoint; old cube S={} handled separately',row_zero_not_assumed=True,ann_all_proved=False)
    report=dict(recipe=recipe,prime=args.prime,v=args.v,finite_fiber_reports=reports,actual_baseline_coordinates=sum(m['dimension'] for m in modules),original_state_forcing_discarded=False,different_summation_domains_not_padded=True,source_only_finite_field_replay=True,characteristic_zero_zero_certificate=False,kernel_all_index_binding=False,ann_all_proved=False,seconds=time.perf_counter()-start);(OUT/'actual_stratified_raw_target.json').write_text(json.dumps(report,separators=(',',':'))+'\n');print(json.dumps({k:value for k,value in report.items() if k not in ['recipe','finite_fiber_reports']}),flush=True)
if __name__=='__main__':main()
