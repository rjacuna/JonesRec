"""Profile the genuine remaining-born3 forcing before finite-color closure.

Read each atomic coefficient shard separately. Source11 comes from the
actual finite first box and child; both remaining faces keep their true
values. The profile supplies exact pole budgets, not an Ann premise.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();p=OUT/'actual_integrated_birth_strata.sobj';births=load(str(p))
    born=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    F=GF(1000003);P=PolynomialRing(F,'X2');K=P.fraction_field();Y=K(P.gen());v=F(4);N=v**2;q=v**2;e=N**2
    def original(f,NN=N):
        def poly(p):
            out=K(0)
            for (a,b,x,y,z),c in p.dict().items():
                if x or z or y%2:raise ArithmeticError('born3 actual coefficient retains a born/first/odd index')
                out+=F(c)*v**a*NN**b*Y**(y//2)
            return out
        den=poly(f.denominator())
        if not den:raise ArithmeticError('born3 original denominator vanishes identically at actual color')
        return poly(f.numerator())/den
    M=born['readout_transports'][1].apply_map(original).change_ring(K)
    C=born['readout_transports'][3].apply_map(original).change_ring(K)
    Mnew=born['readout_transports'][1].apply_map(lambda f:original(f,v*N)).change_ring(K)
    def at(f,y):
        den=f.denominator()(y)
        if not den:raise ArithmeticError('born3 actual source coefficient guard fails')
        return F(f.numerator()(y))/den
    selection=[0,1,2,4,5,6,7,8,10,11,15]
    states={n:{r['indices'][1]:vector(F,[r['state'][i] for i in selection]) for r in born['actual_source_states'] if r['n']==n} for n in [2,3]}
    for k in range(2):
        if M.apply_map(lambda f:at(f,v**(2*k))).change_ring(F)*states[2][k]!=states[2][k+1]:raise ArithmeticError('genuine born3 strict remaining-index source law fails')
    for k in range(3):
        if C.apply_map(lambda f:at(f,v**(2*k))).change_ring(F)*states[2][k]!=states[3][k]:raise ArithmeticError('genuine born3 original old-box color source law fails')
    D=Mnew.apply_map(lambda f:at(f,e)).change_ring(F)*C.apply_map(lambda f:at(f,e)).change_ring(F)
    if D*states[2][2]!=states[3][3]:raise ArithmeticError('genuine born3 terminal diagonal color law fails')
    cache={}
    def profile(A):
        poles={};maximum_degree=-1;nonzero=0
        for f in A:
            if not f:continue
            nonzero+=1;degree=int(f.numerator().degree()-f.denominator().degree());maximum_degree=max(maximum_degree,degree)
            den=f.denominator()
            if den not in cache:
                cache[den]=[]
                for a,m in den.factor():
                    if a.degree()!=1:raise ArithmeticError('genuine born3 forcing has an unretained nonlinear pole')
                    cache[den].append((F(-a[0]/a[1]),int(m)))
            for pole,order in cache[den]:poles[pole]=max(poles.get(pole,0),order)
        return dict(poles=[dict(root=int(a),order=b) for a,b in sorted(poles.items(),key=lambda x:int(x[0]))],maximum_infinity_degree=maximum_degree,nonzero=nonzero)
    manifest_path=OUT/'actual_integrated_final_color_moment_full_zero_future_n2_shards/manifest.json';manifest=json.loads(manifest_path.read_text())
    rows=0;profiled=[];allpoles={};maxdegree=-1;nonzero=0
    def forcing(f):
        def constant(c):
            if c.numerator().degree()>0 or c.denominator().degree()>0:raise ArithmeticError('born3 forcing retains formal third index')
            return F(c.numerator()[0])/c.denominator()[0]
        def poly(p):return P([constant(c) for c in p.list()])
        return K(poly(f.numerator()))/poly(f.denominator())
    for shard in manifest['shards']:
        sp=Path(shard['path'])
        if hashlib.sha256(sp.read_bytes()).hexdigest()!=shard['sha256']:raise ArithmeticError('actual original color shard bytes changed')
        payload=load(str(sp));values=[]
        for r in payload['records']:
            values+=list(r['actual_old_born3_box11_row'].apply_map(forcing));rows+=1
        part=profile(values);nonzero+=part['nonzero'];maxdegree=max(maxdegree,part['maximum_infinity_degree'])
        for pole in part['poles']:allpoles[pole['root']]=max(allpoles.get(pole['root'],0),pole['order'])
        profiled.append(dict(path=str(sp),sha256=shard['sha256'],rows=len(payload['records'])))
        del payload,values
    report=dict(status='genuine_born3_remaining_box_forcing_profiled',n=2,next_n=3,v=4,prime=1000003,
        source_dimension=11,source_index_profile=profile(M.list()),source_color_profile=profile(C.list()),
        folded_actual_third_color_rows=rows,folded_actual_born3_box_poles=[dict(root=a,order=b) for a,b in sorted(allpoles.items())],
        folded_actual_born3_box_maximum_infinity_degree=maxdegree,folded_nonzero_forcing_entries=nonzero,
        original_source_strict_remaining_index_replays=22,actual_old_box_color_replays=33,actual_strict_diagonal_terminal_replays=11,
        actual_lower_and_terminal_faces_retained=True,source_artifact=dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()),
        original_coefficient_shards=profiled,complete_third_moment_batch=rows==1068,
        genuine_born3_finite_moment_color_closure_complete=False,characteristic_zero=False,
        no_source_or_annihilation_premise=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/'actual_integrated_born3_color_forcing_profile_n2.json';path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
