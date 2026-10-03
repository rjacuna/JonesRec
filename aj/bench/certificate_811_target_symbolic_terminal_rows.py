"""Retain the five exact terminal source rows used by the raw9 candidate.

These are coefficient certificates, with independently proved Lean source
theorems available for their geometries. Binding these serialized coefficients
to those theorems remains an explicit obligation.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,matrix,vector
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    started=time.perf_counter();R=PolynomialRing(QQ,names=('v','N'));F=R.fraction_field();v,N=map(F,R.gens())
    pointpath=OUT/'actual_integrated_second_terminal_relations.sobj'
    firstpath=OUT/'actual_integrated_terminal_two_first_primitive_char0.sobj'
    point,first=load(str(pointpath)),load(str(firstpath))
    def at_endpoint(f):
        def poly(p):return sum((F(c)*v**i*N**j*(N**2)**(y+z) for (i,j,y,z),c in p.dict().items()),F(0))
        return poly(f.numerator())/poly(f.denominator())
    E=point['pointwise_embedding'].apply_map(at_endpoint).change_ring(F)
    image=matrix(F,11,E.ncols()+1);image[:10,:E.ncols()]=E;image[10,E.ncols()]=1
    faces=image.left_kernel().basis_matrix()
    if faces.nrows()!=3 or faces*image!=0:raise ArithmeticError('terminal pointwise rank changed')
    scalar=first['actual_terminal_scalar_constraints2x8'].change_ring(F)
    piv=list(map(int,point['pivot_indices']));rows=[]
    for r in faces.rows():
        row=vector(F,1319);row[1308:]=r;rows.append(row)
    for r in scalar.rows():
        row=vector(F,1319)
        for j,i in enumerate(piv):row[1308+i]=r[j]
        row[1318]=r[7];rows.append(row)
    H=matrix(F,rows);fp=GF(1000003)
    def sample(f):return fp(f.numerator().change_ring(fp)(4,16))/f.denominator().change_ring(fp)(4,16)
    oldfaces=load(str(OUT/'actual_integrated_augmented_source_relations_faces_0_6_n2.sobj'))['relations']
    oldfirst=load(str(OUT/'actual_integrated_augmented_source_relations_first_terminal_0_2_n2.sobj'))['relations']
    if H[:3].apply_map(sample).change_ring(fp).row_space()!=oldfaces[3:].row_space():
        raise ArithmeticError('terminal face space differs from frozen source')
    if H[3:].apply_map(sample).change_ring(fp)!=oldfirst:raise ArithmeticError('terminal first rows differ')
    report=dict(status='exact_symbolic_terminal_five_source_rows',field='QQ(v,N)',rows=5,
        exact_pointwise_kernel_identity=True,frozen_source_spaces_recovered=True,
        actual_source_binding_kernel_checked=False,generic_target_closure_proved=False,
        inputs=[origin(pointpath),origin(firstpath)],seconds=time.perf_counter()-started)
    stem='actual_raw9_symbolic_terminal_five_source_rows_char0'
    atomic_save(OUT/(stem+'.sobj'),dict(rows=H,terminal_image11x8=image,face_kernel3x11=faces,
        first_constraints2x8=scalar,selectors=piv,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
