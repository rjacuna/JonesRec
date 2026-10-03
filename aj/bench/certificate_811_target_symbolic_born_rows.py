"""Exact born-axis finite relation bank for the raw9 closure certificate."""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,matrix,vector
from certificate_811_target_symbolic_source_rows import SourceFiber
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    started=time.perf_counter();owner=SourceFiber();b=owner.born;F,K,Y,q=owner.F,b.K,b.Y,owner.q
    principal=b.M.apply_map(lambda f:b.at(f*(Y-owner.e),owner.e)).change_ring(F)
    charts=[('linear_all',matrix(F,11,0),Y-owner.x0),
            ('constant_regular_terminal',principal,K(1)),
            ('zero_resonance',b.M.apply_map(lambda f:b.at(f,F(0))).change_ring(F)/q-matrix.identity(F,11),1/Y-1/owner.x0),
            ('self_preimage',b.M.apply_map(lambda f:b.at(f,owner.s/q)).change_ring(F),1/(Y-owner.s)-1/(owner.x0-owner.s)),
            ('base_preimage',b.M.apply_map(lambda f:b.at(f,owner.p/q)).change_ring(F),1/(Y-owner.p)-1/(owner.x0-owner.p))]
    rows=[];records=[];dims={}
    for kind,A,shape in charts:
        basis=A.left_kernel().basis_matrix();dims[kind]=basis.nrows()
        for a in basis.rows():
            primitive=a.change_ring(K)*shape;literal=b.delta(primitive)
            coeff,correction,_,_=b.reduce(literal);primitive-=correction
            reconstruct=vector(K,[sum((K(coeff[11*j+t])*h for j,h in enumerate(b.shapes)),K(0)) for t in range(11)])
            if b.delta(primitive)!=reconstruct:raise ArithmeticError('generic born primitive replay failed')
            lower=primitive.apply_map(lambda f:b.at(f,F(1))).change_ring(F)
            upper=(primitive.apply_map(b.shift)*b.M).apply_map(lambda f:b.at(f,owner.e)).change_ring(F)
            row=vector(F,1319);row[1242:1297]=coeff;row[1297:1308]=lower;row[1308:]=-upper
            rows.append(row);records.append(dict(kind=kind,kernel_row=a,primitive=primitive,
                coefficient55=coeff,lower11=lower,canonical_upper11=upper))
        print(json.dumps(dict(stage='born_family_passed',kind=kind,nullity=basis.nrows(),seconds=time.perf_counter()-started)),flush=True)
    H=matrix(F,rows)
    report=dict(status='exact_symbolic_born_source_relation_bank',coefficient_field='QQ(v,N)',
        source_rows=H.nrows(),kernel_dimensions={k:int(v) for k,v in dims.items()},
        exact_coefficient_and_endpoint_identities=True,both_actual_born_faces_retained=True,
        natural_guards_kernel_checked=False,actual_source_binding_kernel_checked=False,
        generic_target_closure_proved=False,ann_all_proved=False,inputs=owner.inputs,
        seconds=time.perf_counter()-started)
    stem='actual_raw9_symbolic_born_source_rows_char0';atomic_save(OUT/(stem+'.sobj'),dict(rows=H,records=records,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
