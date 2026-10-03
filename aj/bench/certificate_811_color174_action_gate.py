"""Independent actual-coordinate gate for the opt-in 87-core color action.

No production source is changed. The immutable actual source matrix, cached
formal-parameter matrix and two saved actual source rows are bound exactly.
All174 outputs, including lower32/terminal12, are compared with full action.
"""
import argparse,hashlib,json,sys,time
from copy import copy
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import PolynomialRing,QQ,matrix,vector
from streaming_sage_pickle import load
from color174_rational_matrix_action import Color174RowAction as Tensor174RowAction
from bulk_flat_rational_matrix_action import BulkFlatRowAction

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def selftest():
    P=PolynomialRing(QQ,['v','N']);F=P.fraction_field();U=PolynomialRing(F,'Z');K=U.fraction_field();Z=K(U.gen());v,N=map(K,P.gens())
    R=-v**14*N**6*(v**6*N**4-1)*(v**4*N**2-Z)/((v**10*N**4-1)*(v**4*N**2*Z-1));S=R
    source=matrix(K,174,174,sparse=True)
    for i,j,c in [(0,0,K(2)),(2,3,Z+v),(64,65,1/Z),(65,80,N),(81,86,v/Z),(86,81,Z-N)]:
        source[2*i,2*j]=R*c;source[2*i,2*j+1]=S*c;source[2*i+1,2*j+1]=c
    act=Tensor174RowAction(K,source);baseline=BulkFlatRowAction(K)
    row=vector(K,[K(i+1)/(Z+v) for i in range(174)])
    result=act(row,source);expected=baseline(row,source)
    if not baseline.equal(result,expected):raise ArithmeticError('synthetic full-coordinate action')
    if not baseline.equal(act(row,source),expected):raise ArithmeticError('immutable cache replay')
    if act(vector(K,174),source)!=vector(K,174):raise ArithmeticError('zero row')
    bad=copy(source);bad[1,0]=1
    try:Tensor174RowAction(K,bad).bind_source()
    except ArithmeticError:pass
    else:raise ArithmeticError('lower-left block mutation accepted')
    fallback=matrix(K,[[1,Z],[0,1]]);r=vector(K,[1,2])
    if act(r,fallback)!=r*fallback:raise ArithmeticError('unrelated matrix fallback')
    print(json.dumps(dict(selftest_checks=5,full_coordinates=174,scope='opt-in backend only')),flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--self-test',action='store_true');args=ap.parse_args()
    if args.self_test:selftest();return
    started=time.perf_counter()
    cache=OUT/'actual_raw9_parameter_fiber_char0_v_N.sobj';rows=OUT/'actual_raw9_physical_pullback_char0_offset1.sobj';source=OUT/'actual_integrated_third_color_char0.sobj'
    pins=[(cache,'e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930'),(rows,'f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165'),(source,'00f47ca5e4c487cad2f7ef4060f232ae88ada17aa870137802f17cc51b61dd8c')]
    for p,h in pins:
        if sha(p)!=h:raise ArithmeticError('immutable input changed:'+str(p))
    cached=load(str(cache));saved=load(str(rows));original=load(str(source))['coupled_color_transport174'];M=cached['fiber_fields']['C'];K=M.base_ring()
    tensor=Tensor174RowAction(K,M,trace=True);baseline=BulkFlatRowAction(K)
    binding=tensor.bind_source()
    # Direct multivariate conversion independent of the nested-field backend.
    def direct(f):
        def pol(p):return tensor.flat_polynomials({tuple(e):a for e,a in p.dict().items()})
        return tensor.normalize_flat(tensor.G(pol(f.numerator()))/tensor.G(pol(f.denominator())))
    cached_entries=M.dict();original_entries=original.dict()
    if set(cached_entries)!=set(original_entries):raise ArithmeticError('actual source support changed')
    for i,x in original_entries.items():
        if tensor.to_flat(cached_entries[i])!=direct(x):raise ArithmeticError(('actual source coefficient binding',i))
    checks=0;mutations=0;input_profiles=[]
    v=cached['fiber_fields']['v'];q=v*v;Z=K(K.ring().gen())
    names=['actual_weighted_next_color174','original_new_third_row174']
    from certificate_811_integrated_augmented_pullback import ActualFiber
    fiber=ActualFiber.__new__(ActualFiber);fiber.__dict__.update(cached['fiber_fields'])
    for name in names:
        incoming=fiber.weighted(saved['row'][:1068],new=True) if name=='actual_weighted_next_color174' else saved['recipe'][name]
        incoming=vector(K,incoming);incoming.set_immutable()
        expected=baseline(incoming,M);answer=tensor(incoming,M)
        for j in range(174):
            if tensor.to_flat(answer[j])!=baseline.to_flat(expected[j]):raise ArithmeticError(('actual output coordinate differs',name,j))
            checks+=1
        for j in [0,129,130,161,162,173]:
            if tensor.to_flat(answer[j]+1)==baseline.to_flat(expected[j]):raise ArithmeticError('output mutation accepted')
            mutations+=1
        input_profiles.append(dict(name=name,nonzero=sum(bool(x) for x in incoming),quotient130_nonzero=sum(bool(x) for x in incoming[:130]),lower32_nonzero=sum(bool(x) for x in incoming[130:162]),terminal12_nonzero=sum(bool(x) for x in incoming[162:])))
    for i,j in [(0,0),(0,1),(1,0),(1,1),(130,130),(162,162),(173,173)]:
        bad=copy(M);bad[i,j]+=1
        try:Tensor174RowAction(K,bad).bind_source()
        except ArithmeticError:mutations+=1
        else:raise ArithmeticError(('matrix mutation accepted',i,j))
    result=dict(schema='actual.color174.row.action.gate.v1',inputs=[dict(path=str(p),sha256=h) for p,h in pins],backend_sha256=sha(ROOT/'aj/bench/color174_rational_matrix_action.py'),gate_sha256=sha(Path(__file__)),source_nonzero_coordinates_bound=len(original_entries),source_zero_support_bound=True,binding=binding,inputs_profiles=input_profiles,exact_output_coordinates=checks,lower_face_coordinates=64,terminal_face_coordinates=24,mutations_rejected=mutations,production_admitted=False,kernel_ann_all_proved=False,seconds=time.perf_counter()-started)
    (OUT/'actual_color174_row_action_gate.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
if __name__=='__main__':main()
