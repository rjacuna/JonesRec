"""Independent cleared-polynomial replay of common second-axis weight leaves."""
import hashlib,json,time
from pathlib import Path
from sage.all import QQ,PolynomialRing
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    start=time.perf_counter();path=OUT/'actual_integrated_second_two_primitive.json'
    artifact=json.loads(path.read_text());P=PolynomialRing(QQ,names=('v','N','Z'));K=P.fraction_field()
    v,N,Z=P.gens();R=PolynomialRing(K,'Y');Y=R.gen();q=K(v**2);x0=q*N**2
    def scalar(record):
        return K(P({tuple(e):QQ(c) for e,c in record['numerator']}))/P({tuple(e):QQ(c) for e,c in record['denominator']})
    def polynomials(record):
        return tuple(R([scalar(c) for c in record[role]]) for role in ['numerator','denominator'])
    coordinates=set();mutations=0
    for record in artifact['records']:
        coordinate=record['kind'],record['row'],record['col']
        if coordinate in coordinates:raise ArithmeticError('Duplicate common source coordinate')
        coordinates.add(coordinate);delta=int(record['row']==record['col'])
        wn,wd=polynomials(record['weight']);mn,md=polynomials(record['original_connection'])
        if record['kind']==0:
            lhs=wn*md;rhs=wd*((q*Y-x0)*mn-delta*(Y-x0)*md)
            mutation=(wn+wd)*md;phi_terminal=K(N**2-x0)
        else:
            lhs=wn*md*q*Y*x0;rhs=wd*((x0-q*Y)*mn-delta*q*(x0-Y)*md)
            mutation=(wn+wd)*md*q*Y*x0;phi_terminal=1/K(N**2)-1/x0
        if lhs!=rhs:raise ArithmeticError('Common coefficient identity differs')
        if mutation==rhs:raise ArithmeticError('Common weight mutation escaped')
        mutations+=1
        upper=scalar(record['upper']);end_den=wd(K(N**2))
        if not end_den:raise ArithmeticError('Canonical weight endpoint pole survived')
        end_num=wn(K(N**2))
        if end_num!=end_den*(upper-delta*phi_terminal):raise ArithmeticError('Contracted endpoint differs')
        if end_num==end_den*(upper+1-delta*phi_terminal):raise ArithmeticError('Upper mutation escaped')
        mutations+=1
    report=dict(status='independent_common_two_primitive_nonzero_leaf_replay',
        artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_sha256=artifact['report']['source_sha256'],
        serialized_nonzero_weight_coordinates=len(coordinates),mutations_rejected=mutations,
        method='literal cleared polynomial source identity and separately contracted terminal',
        kernel_checked=False,actual_source_binding_complete=False,seconds=time.perf_counter()-start)
    (OUT/'actual_integrated_second_two_primitive_readback.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
