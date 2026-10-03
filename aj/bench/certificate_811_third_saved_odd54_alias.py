"""Export actual saved coupled174 odd rows as three shared literal fractions.

Exact source/table bindings and support are replayed before exporting; Lean
must check their rational identities and actual source transport separately.
"""
import hashlib,json,re,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
sys.path[:0]=[str(ROOT/'aj')]
from sage.all import load,QQ,lcm
from monic_fraction_units import normalize_fraction_units as norm

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    start=time.perf_counter();source=OUT/'actual_integrated_third_source_char0.sobj'
    selectors=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorSelectedBinding811.lean'
    original=load(str(source));M=original['coupled_third_transport174'];K=M.base_ring();v,N,Z=map(K,K.ring().gens())
    keep=[int(x) for x in re.search(r'def originalKeep65 .*?!\[(.*?)\]',selectors.read_text(),re.S).group(1).split(',')]
    selected=[i for i,x in enumerate(keep) if x%2]
    ix=-N*N*Z**2*(v*v-1)**4/((v*v*Z-1)**2*(N*N-Z)*(v**4*N*N*Z-1))
    leaf=(v*v*N*N-Z)*(v**4*N*N*Z-1)/(N*N*Z*v*(v*v-1)**2)
    D=norm(ix*leaf*leaf)
    R=norm(v*v*N*N/((Z-v*v*N*N)*(v**4*N*N*Z-1)))
    S=norm(-v**10*N**6*Z/((v**6*N**4-1)*(v**4*N*N*Z-1)))
    shared=[norm(R*D),norm(S*D),D];rows=[];checks=0;mutations=0
    for i in selected:
        for e in range(2):
            r=2*i+e;expected={2*i:shared[0],2*i+1:shared[1]} if e==0 else {2*i+1:shared[2]}
            sparse={j:norm(M[r,j]) for j in range(174) if M[r,j]}
            if set(sparse)!=set(expected):raise ArithmeticError(('original saved support',r))
            for j in range(174):
                if norm(M[r,j]-expected.get(j,K.zero())):raise ArithmeticError(('original saved coefficient',r,j))
                checks+=1
            if norm(M[r,2*i+1]+1-expected[2*i+1])==0:raise ArithmeticError('mutation accepted')
            mutations+=1;rows.append(dict(original_row=r,entries=[[j,0 if e==0 and j==2*i else 1 if e==0 else 2] for j in sparse]))
    def coefficient(x):
        x=norm(x);z=lcm([a.denominator() for p in [x.numerator(),x.denominator()] for a in p.coefficients()])
        return {k:[[list(map(int,e)),str(QQ(a)*z)] for e,a in getattr(x,k)().dict().items()] for k in ['numerator','denominator']}
    packet=dict(schema='actual.third.saved.odd54.alias.v1',source_sha256=sha(source),selector_sha256=sha(selectors),selected_rows=selected,rows=rows,shared_coefficients=list(map(coefficient,shared)),original_coordinates_checked=checks,mutations_rejected=mutations,kernel_alias_proved=False,ann_proved=False,seconds=time.perf_counter()-start)
    dest=OUT/'actual_integrated_third_saved_odd54_alias.json';dest.write_text(json.dumps(packet,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in packet.items() if k not in ['rows','shared_coefficients']}),flush=True)
if __name__=='__main__':main()
