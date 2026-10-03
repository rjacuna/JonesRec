"""Exact common44 second-axis primitive coefficient laws and contracted faces."""
import hashlib,json,time
from pathlib import Path
from sage.all import load,save,matrix
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    start=time.perf_counter();source=OUT/'actual_integrated_third_source_char0.sobj'
    artifact=load(str(source));M=artifact['original_second44_connection'];L=M.base_ring();Y=L.gen();K=L.base_ring()
    v,N,Z=K.ring().gens();q=v**2;x0=q*N**2;identity=matrix.identity(L,44)
    primitives=[Y-x0,1/Y-1/x0];weights=[];uppers=[];records=[];mutations=0
    def scalar(f):return {role:[[list(e),str(c)] for e,c in getattr(f,role)().dict().items()] for role in ['numerator','denominator']}
    def literal(f):return {role:[scalar(c) for c in getattr(f,role)().list()] for role in ['numerator','denominator']}
    def at(f,point):
        denominator=f.denominator()(point)
        if not denominator:raise ArithmeticError('Uncontracted endpoint pole survived')
        return K(f.numerator()(point))/denominator
    for kind,phi in enumerate(primitives):
        shifted=phi(q*Y);product=shifted*M;W=product-phi*identity
        U=product.apply_map(lambda f:at(f,N**2)).change_ring(K)
        if W.apply_map(lambda f:at(f,N**2)).change_ring(K)!=U-at(phi,N**2)*matrix.identity(K,44):
            raise ArithmeticError('Canonical terminal identity differs')
        weights.append(W);uppers.append(U)
        for i in range(44):
            for j in range(44):
                if W[i,j]:
                    records.append(dict(kind=kind,row=i,col=j,weight=literal(W[i,j]),original_connection=literal(M[i,j]),upper=scalar(U[i,j])))
                    if W[i,j]+1==shifted*M[i,j]-(phi if i==j else 0):
                        raise ArithmeticError('Weight mutation escaped')
                    mutations+=1
    report=dict(status='exact_common44_two_primitive_coefficient_laws_exported',source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
        primitive_rows=88,nonzero_weight_coordinates=len(records),mutations_rejected=mutations,
        coefficient_variables=['v','N','Z'],formal_second_index='Y',both_faces_retained=True,
        upper_product_contracted_before_evaluation=True,kernel_coefficient_binding_complete=False,actual_source_binding_complete=False,seconds=time.perf_counter()-start)
    save(dict(original_second44=M,primitives=primitives,weights=weights,contracted_uppers=uppers,report=report),str(OUT/'actual_integrated_second_two_primitive.sobj'))
    (OUT/'actual_integrated_second_two_primitive.json').write_text(json.dumps(dict(report=report,records=records),indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
