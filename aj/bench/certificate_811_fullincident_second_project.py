"""Boundary-ready exact residual projection for the complete44 source module.

First repair movingflux joint-face derivatives by retained linear relations.
Then quotient only by fluxes preserving those double zeros. Original first-
axis physical corrections and every lower boundary obligation remain open.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--formal',action='store_true');ap.add_argument('--unrestricted-upper',action='store_true');ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();start=time.perf_counter();stem='fullincident_'+args.chart+'_second'
    chart=load(str(OUT/(stem+'_residual_'+('formal' if args.formal else 'fiber')+'.sobj')));K=chart['field'];M=chart['connection'];L=M.base_ring();R=L.ring();Y=R.gen();dim=M.ncols()
    v,N=map(K,K.ring().gens()[:2]) if args.formal else (K(2),K(3));p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    H=chart['relation_matrix'] if args.unrestricted_upper else chart['boundary_preserving_relations'];F=chart['flux_matrix'] if args.unrestricted_upper else chart['boundary_preserving_coefficients']*chart['flux_matrix'];piv=list(H.pivots());rest=[i for i in range(H.ncols()) if i not in piv];C=H.matrix_from_columns(piv).inverse()
    if C*H.matrix_from_columns(piv)!=matrix.identity(K,len(piv)):raise ArithmeticError('exact canonical residual inverse')
    Jp=matrix(K,H.ncols(),len(piv));Jr=matrix(K,H.ncols(),len(rest))
    for j,i in enumerate(piv):Jp[i,j]=1
    for j,i in enumerate(rest):Jr[i,j]=1
    project=Jr-Jp*C*H.matrix_from_columns(rest);correction=Jp*C*F
    joint=chart['report']['joint_second_face_coordinates'];
    def at(f,z):return f.numerator()(z)/f.denominator()(z)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta(b):return b.apply_map(shift)*M-b
    shapes=[L(1),L(1)/(Y-p),L(1)/(Y-s),L(1)/(Y-s)**2]
    basis=matrix(L,H.ncols(),dim,lambda i,j:shapes[i//dim] if i%dim==j else L(0));retained=basis.matrix_from_rows(rest)
    replays=0
    for i in range(H.ncols()):
        if basis.row(i)!=delta(correction.row(i))+project.row(i).change_ring(L)*retained:raise ArithmeticError('exact physical source44 residual quotient replay')
        if not args.unrestricted_upper and any(at(correction[i,j].derivative(),x0) for j in joint):raise ArithmeticError('projector loses physical upper doublezero')
        replays+=dim
    report=dict(characteristic_zero=args.formal,actual_source_ambient_dimension=H.ncols(),original_first_quotient_dimension=dim,boundary_ready_retained_dimension=len(rest),quotient_pivot_indices=piv,retained_original_indices=rest,exact_original44_coordinate_replays=replays,second_face_doublezero_preserved=not args.unrestricted_upper,upper_derivative_defects_retained=args.unrestricted_upper,firstaxis_lower_face_dropped=False,actualfullsource_finite_sum_kernel_bound=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(field=K,connection=M,physical_ambient_basis=basis,physical_retained_basis=retained,projection=project,quotient_flux_correction=correction,relation_inverse=C,report=report)
    if not args.formal:
        source=load(str(OUT/(stem+'_moving_prefix.sobj')));linearidx=[i for i,r in enumerate(chart['records']) if r['kind']=='linear'];Fl=chart['flux_matrix'].matrix_from_rows(linearidx);Hl=chart['relation_matrix'].matrix_from_rows(linearidx);Dl=chart['derivative_matrix'].matrix_from_rows(linearidx);selected=list(Dl.transpose().pivots());sub=Dl.matrix_from_rows(selected);inv=sub.inverse()
        if sub*inv!=matrix.identity(K,len(joint)):raise ArithmeticError('linear face derivative inverse')
        records=[];rawtarget=vector(L,dim);flux_target=vector(L,dim);remainder_target=vector(K,len(rest))
        for rec in source['records']:
            coefficients=[]
            for shape in range(4):
                for f in rec['remainder']:
                    if shape==0:
                        c=K(f.numerator().leading_coefficient()/f.denominator().leading_coefficient()) if f and f.numerator().degree()==f.denominator().degree() else K(0)
                    elif shape==1:
                        if f.denominator()(p):c=K(0)
                        else:c=K(f.numerator()(p)/f.denominator().quo_rem(Y-p)[0](p))
                    elif shape==3:c=at(f*(Y-s)**2,s)
                    else:
                        c2=at(f*(Y-s)**2,s);g=f-L(c2)/(Y-s)**2
                        c=K(0) if g.denominator()(s) else K(g.numerator()(s)/g.denominator().quo_rem(Y-s)[0](s))
                    coefficients.append(c)
            coeff=vector(K,coefficients)
            if coeff.change_ring(L)*basis!=rec['remainder']:raise ArithmeticError('actual44 original source residue extraction')
            derivative=vector(K,[at(rec['flux'][j].derivative(),x0) for j in joint]);weights=vector(K,len(joint)) if args.unrestricted_upper else (-derivative)*inv;fullw=vector(K,Fl.nrows())
            for i,w in zip(selected,weights):fullw[i]=w
            repaired_flux=rec['flux']+fullw.change_ring(L)*Fl;repaired_coeff=coeff-fullw*Hl
            final_coeff=repaired_coeff*project;final_flux=repaired_flux+repaired_coeff.change_ring(L)*correction
            if rec['source']!=delta(final_flux)+final_coeff.change_ring(L)*retained:raise ArithmeticError('original color source44 boundary-ready replay')
            if (not args.unrestricted_upper and any(at(final_flux[j].derivative(),x0) for j in joint)) or any(at(f,x0) for f in final_flux):raise ArithmeticError('physical boundaryready flux normalization mismatch')
            upper_factors=[];lower_values=[]
            for j,f in enumerate(final_flux):
                order=2 if j in joint and not args.unrestricted_upper else 1;factor=f/(Y-x0)**order
                if not factor.denominator()(x0):raise ArithmeticError('upper physical secondflux factor singular')
                upper_factors.append(dict(quotient44_coordinate=j,order=order,factor=factor));lower_values.append(at(f,K(1)))
            record=dict(color=rec['color'],original_source=rec['source'],physical_second_flux44=final_flux,retained_coefficients=final_coeff,upper_derivative_defects=[at(final_flux[j].derivative(),x0) for j in joint],upper_factors=upper_factors,lower_values=lower_values,firstaxis_correction_recipe='original firstaxis color flux minus shift_k2(secondflux44) * actual44 firstaxis transport correction',exact_actual_source44_identity=True);records.append(record)
            a=source['operator_coefficients'][rec['color']];rawtarget+=a*rec['source'];flux_target+=a*final_flux;remainder_target+=a*final_coeff
            print(json.dumps(dict(phase='actual44_second_boundary_ready_color',color=rec['color'],retained_dimension=len(rest),seconds=time.perf_counter()-start)),flush=True)
        if rawtarget!=delta(flux_target)+remainder_target.change_ring(L)*retained:raise ArithmeticError('raw stored Ahat complete44 target replay fails')
        # Reject a perturbation of the actualflux, not only an unrelated checksum.
        bad=vector(L,flux_target);bad[0]+=L(Y-x0)
        if rawtarget==delta(bad)+remainder_target.change_ring(L)*retained:raise ArithmeticError('tampered physical source44 flux accepted')
        artifact.update(records=records,operator_coefficients=source['operator_coefficients'],raw_original_Ahat_target=rawtarget,physical_second_target_flux=flux_target,target_remainder142=remainder_target,target_remainder=remainder_target,linear_derivative_inverse=inv)
        report.update(colors=len(records),exact_raw_stored_Ahat_target44_replay=True,raw_Ahat_sha256=source['report']['original_fixed_Ahat_sha256'],physical_flux_mutation_rejected=True,nonzero_target_residual_coordinates=[i for i,c in enumerate(remainder_target) if c],secondaxis_lower_nonzero_flux_entries=sum(bool(c) for r in records for c in r['lower_values']),seconds=time.perf_counter()-start)
    save(artifact,str(OUT/(stem+('_unrestricted_project_' if args.unrestricted_upper else '_project_')+('formal' if args.formal else 'fiber')+'.sobj')));(OUT/(stem+('_unrestricted_project_' if args.unrestricted_upper else '_project_')+('formal' if args.formal else 'fiber')+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
