"""Exact finite residual flux chart for the complete actual44 second module.

Retain zero/self/infinity kernels and boundary derivative restrictions.
This is a symbolic GF(p)(X3) diagnostic, not a characteristic-zero proof.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--formal',action='store_true');ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();stem='fullincident_'+args.chart;start=time.perf_counter();data=load(str(OUT/(stem+'_second_moving_prefix.sobj')))
    if args.formal:
        chart=load(str(OUT/(stem+'_quotient_formal.sobj')));P=PolynomialRing(QQ,names=('v','N','X3'));K=P.fraction_field();v,N,Z=map(K,P.gens());R=PolynomialRing(K,'X2');Y=R.gen();L=R.fraction_field();keep=data['report']['actual_readout_original_indices']
        def embed(f):
            def pol(p):
                out=R(0)
                for (a,b,c,d),z in p.dict().items():out+=K(z)*v**a*N**b*Y**c*Z**d
                return out
            return L(pol(f.numerator()))/pol(f.denominator())
        M=chart['transports'][0].matrix_from_rows_and_columns(keep,keep).apply_map(embed).change_ring(L)
    else:
        M=data['connection'];K=data['field'];L=M.base_ring();R=L.ring();Y=R.gen();v=K(2);N=K(3)
    dim=M.ncols();p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def at(f,z):return f.numerator()(z)/f.denominator()(z)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta(b):return b.apply_map(shift)*M-b
    def infinity(f):
        if not f:return K(0)
        deg=f.numerator().degree()-f.denominator().degree()
        if deg>0:raise ArithmeticError('full44 index matrix grows at infinity')
        return K(0) if deg<0 else f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
    charts=[('zero',M.apply_map(lambda f:at(f,0)).change_ring(K)/v**2-matrix.identity(K,dim),L(1)/Y-1/x0),
            ('self',M.apply_map(lambda f:at(f,s/v**2)).change_ring(K),L(1)/(Y-s)-1/(x0-s)),
            ('linear',v**2*M.apply_map(infinity).change_ring(K)-matrix.identity(K,dim),L(Y-x0))]
    records=[];geometry=data['report']['actual_readout_original_indices'];physical_states=[0,0,4,4,4,8,8,8,12,12,12,12]+([12] if args.chart=='boundary13' else [])
    joint=[i for i,original in enumerate(geometry) if physical_states[original//4] in [4,12] and original%4>=2]
    coefficient_rows=[];flux_rows=[];kernel_data=[]
    for name,A,shape in charts:
        basis=A.left_kernel().basis_matrix();kernel_data.append(dict(kind=name,constraint=A,basis=basis))
        for row in basis.rows():
            flux=row.change_ring(L)*shape;difference=delta(flux);groups=[[],[],[],[]]
            for f in difference:
                if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('residual flux created infinity term')
                q,proper=f.numerator().quo_rem(f.denominator());c0=K(q[0])
                def residue(a,z):
                    if a.denominator()(z):return K(0)
                    den,rem=a.denominator().quo_rem(Y-z)
                    if rem or not den(z):raise ArithmeticError('residual simple-pole mismatch')
                    return a.numerator()(z)/den(z)
                cbase=residue(f,p);cself2=at(f*(Y-s)**2,s);cself1=residue(f-L(cself2)/(Y-s)**2,s)
                restored=L(c0)+L(cbase)/(Y-p)+L(cself1)/(Y-s)+L(cself2)/(Y-s)**2
                if restored!=f:raise ArithmeticError('residual flux creates undeclared pole')
                for g,c in zip(groups,[c0,cbase,cself1,cself2]):g.append(c)
            coefficients=vector(K,[c for g in groups for c in g]);coefficient_rows.append(coefficients);flux_rows.append(flux)
            records.append(dict(kind=name,flux=flux,delta_coefficients=coefficients,exact_original44_identity=True))
        print(json.dumps(dict(phase='source44_residual_flux_kernel',kind=name,dimension=basis.nrows(),seconds=time.perf_counter()-start)),flush=True)
    H=matrix(K,coefficient_rows);F=matrix(L,flux_rows);derivatives=matrix(K,[[at(f.derivative(),x0) for j,f in enumerate(row) if j in joint] for row in F.rows()]);boundary_preserving=derivatives.left_kernel().basis_matrix()
    restricted=boundary_preserving*H
    report=dict(actual_complete_first_source_module=True,original_first_quotient_dimension=dim,complete_firstincident_physical_metadata_retained=True,residual_ambient_dimension=4*dim,unrestricted_flux_parameters=H.nrows(),unrestricted_relation_rank=H.rank(),unrestricted_quotient_dimension=4*dim-H.rank(),joint_second_face_coordinates=joint,joint_face_derivative_constraint_rank=derivatives.rank(),doublezero_preserving_parameter_dimension=boundary_preserving.nrows(),doublezero_preserving_relation_rank=restricted.rank(),doublezero_quotient_dimension=4*dim-restricted.rank(),kernel_dimensions={d['kind']:d['basis'].nrows() for d in kernel_data},exact_residual_flux_rows=len(records),formal_parameters=['v','N','X3'] if args.formal else ['X3'],characteristic_zero=args.formal,remaining_all14_fixed_target_and_lowerfaces_open=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connection=M,relation_matrix=H,flux_matrix=F,kernel_data=kernel_data,records=records,derivative_matrix=derivatives,boundary_preserving_coefficients=boundary_preserving,boundary_preserving_relations=restricted,report=report),str(OUT/(stem+'_second_residual_'+('formal' if args.formal else 'fiber')+'.sobj')))
    (OUT/(stem+'_second_residual_'+('formal' if args.formal else 'fiber')+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
