"""Residual second-axis chart for actual integrated44 plus birth1 source.

Retains actual finite-sum face defects; no per-component doublezero is
imposed. Exact field quotient identities do not prove source AnnAll.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--suffix',default='');args=ap.parse_args();name='actual_integrated44_second_quotient'+args.suffix
    start=time.perf_counter();data=load(str(OUT/('actual_integrated44_second_moving'+args.suffix+'.sobj')));M=data['connection'];L=M.base_ring();R=L.ring();K=R.base_ring();Y=R.gen();v=K(data['report']['v']);N=K(data['report']['N']);dim=44;p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def at(f,z):
        if not f.denominator()(z):raise ArithmeticError('residual original source denominator guard failed')
        return K(f.numerator()(z))/f.denominator()(z)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta(b):return b.apply_map(shift)*M-b
    def infinity(f):
        if not f:return K(0)
        d=f.numerator().degree()-f.denominator().degree()
        if d>0:raise ArithmeticError('integrated44 source grows at infinity')
        return K(0) if d<0 else f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
    def simple_residue(f,z):
        if f.denominator()(z):return K(0)
        d,r=f.denominator().quo_rem(Y-z)
        if r or not d(z):raise ArithmeticError('remaining simple pole chart mismatch')
        return K(f.numerator()(z)/d(z))
    def coefficients(f):
        q,_=f.numerator().quo_rem(f.denominator())
        if q.degree()>0:raise ArithmeticError('residual class requires larger polynomial degree')
        c0=K(q[0]);cp=simple_residue(f,p);c2=at(f*(Y-s)**2,s);c1=simple_residue(f-L(c2)/(Y-s)**2,s)
        if f!=L(c0)+L(cp)/(Y-p)+L(c1)/(Y-s)+L(c2)/(Y-s)**2:raise ArithmeticError('undeclared source residual pole')
        return [c0,cp,c1,c2]
    def grouped(row):
        cs=[coefficients(f) for f in row]
        return vector(K,[c[i] for i in range(4) for c in cs])
    charts=[('zero',M.apply_map(lambda f:at(f,0)).change_ring(K)/v**2-matrix.identity(K,dim),L(1)/Y-1/x0),('self',M.apply_map(lambda f:at(f,s/v**2)).change_ring(K),L(1)/(Y-s)-1/(x0-s)),('linear',v**2*M.apply_map(infinity).change_ring(K)-matrix.identity(K,dim),L(Y-x0))];records=[];rows=[];fluxes=[];kernels=[]
    for kind,A,shape in charts:
        basis=A.left_kernel().basis_matrix();kernels.append(dict(kind=kind,original_constraint=A,basis=basis))
        for row in basis.rows():
            flux=row.change_ring(L)*shape;difference=delta(flux);cs=grouped(difference)
            rows.append(cs);fluxes.append(flux);records.append(dict(kind=kind,flux=flux,coefficient_classes=cs,exact_source_matrix_difference=difference,lower_values=[at(f,1) for f in flux],upper_zero=all(at(f,x0)==0 for f in flux),upper_derivatives=[at(f.derivative(),x0) for f in flux]))
        print(json.dumps(dict(phase='integrated44_second_residual_kernel',kind=kind,dimension=basis.nrows(),seconds=time.perf_counter()-start)),flush=True)
    H=matrix(K,rows);Fl=matrix(L,fluxes);pivots=list(H.transpose().pivots());independent=H.matrix_from_rows(pivots);columnpivots=list(independent.pivots());inverse=independent.matrix_from_columns(columnpivots).inverse()
    if inverse*independent.matrix_from_columns(columnpivots)!=matrix.identity(K,len(pivots)):raise ArithmeticError('actual44 residual chart inverse failed')
    keep=[j for j in range(4*dim) if j not in columnpivots];projection=matrix(K,4*dim,len(keep));corrections=matrix(L,4*dim,dim)
    for i in range(4*dim):
        cs=vector(K,4*dim);cs[i]=1;weights=vector(K,[cs[j] for j in columnpivots])*inverse;residual=cs-weights*independent
        if any(residual[j] for j in columnpivots):raise ArithmeticError('residual elimination pivot failed')
        projection[i,:]=vector(K,[residual[j] for j in keep]);corrections[i,:]=weights.change_ring(L)*Fl.matrix_from_rows(pivots)
    targetcoeff=grouped(data['remainder']);reduced=targetcoeff*projection;correction=targetcoeff.change_ring(L)*corrections;ambient=matrix(L,4*dim,dim)
    for shape,form in enumerate([L(1),L(1)/(Y-p),L(1)/(Y-s),L(1)/(Y-s)**2]):
        for j in range(dim):ambient[shape*dim+j,j]=form
    retained=ambient.matrix_from_rows(keep)
    if data['remainder']!=delta(correction)+reduced.change_ring(L)*retained:raise ArithmeticError('fixed actual44 source quotient replay failed')
    totalflux=data['flux']+correction
    if data['original_target']!=delta(totalflux)+reduced.change_ring(L)*retained:raise ArithmeticError('full fixed actual44 target residual replay failed')
    report=dict(status='fixed_actual_integrated44_second_residual_quotient',original_source_states=44,actual_birth1_source_coordinates=4,ambient_classes=176,kernel_dimensions={r['kind']:r['basis'].nrows() for r in kernels},exact_relation_rank=len(pivots),remaining_second_quotient_dimension=len(keep),fixed_target_nonzero_quotient_coordinates=[i for i,f in enumerate(reduced) if f],exact_original_target_rational_replay=True,all_flux_lower_values_retained=True,upper_derivatives_retained=True,actual_second_created_strata_required=True,per_component_doublezero_not_imposed=True,prime=data['report']['prime'],v=data['report']['v'],N=data['report']['N'],characteristic_zero=False,third_axis_solver_open=True,source_boundary_kernel_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(connection=M,relation_matrix=H,flux_matrix=Fl,kernel_constraints=kernels,projection=projection,quotient_flux_corrections=corrections,ambient_physical44_basis=ambient,retained_physical44_basis=retained,retained_indices=keep,target_remainder=reduced,complete_second_flux=totalflux,original_target=data['original_target'],records=records,report=report),str(OUT/(name+'.sobj')));(OUT/(name+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
