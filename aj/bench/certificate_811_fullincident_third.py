"""Induced third-index transport of the complete boundary-ready second quotient.

Every row replays in the original44 first quotient, carrying a second-axis
correction and retaining its first-axis physical lift recipe. No face is
silently discarded. A failure is an incomplete chart, not nonexistence.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--formal',action='store_true');ap.add_argument('--unrestricted-upper',action='store_true');ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();start=time.perf_counter();suffix='formal' if args.formal else 'fiber';stem='fullincident_'+args.chart
    second=load(str(OUT/(stem+'_second'+('_unrestricted_project_' if args.unrestricted_upper else '_project_')+suffix+'.sobj')));residual=load(str(OUT/(stem+'_second_residual_'+suffix+'.sobj')));first=load(str(OUT/(stem+'_quotient_formal.sobj')));geometry=json.loads((OUT/(stem+'_geometry.json')).read_text());keep=geometry['actual_readout_reachable_indices']
    K=second['field'];M=second['connection'];L=M.base_ring();Y=L.ring().gen();dim=M.ncols();v,N=map(K,K.ring().gens()[:2]) if args.formal else (K(2),K(3));Z=K(K.ring().gens()[-1]);p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def embed(f):
        def pol(p):
            out=L.ring()(0)
            for (a,b,c,d),z in p.dict().items():out+=K(z)*v**a*N**b*Y**c*Z**d
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    M3=first['transports'][1].matrix_from_rows_and_columns(keep,keep).apply_map(embed).change_ring(L)
    def at(f,z):return f.numerator()(z)/f.denominator()(z)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta(b):return b.apply_map(shift)*M-b
    def infinity(f):
        if not f:return K(0)
        deg=f.numerator().degree()-f.denominator().degree()
        if deg>0:raise ArithmeticError('actual44 second matrix unbounded at infinity')
        return K(0) if deg<0 else f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
    A=v**2*M.apply_map(infinity).change_ring(K)-matrix.identity(K,dim);rowpiv=list(A.transpose().pivots());colpiv=list(A.pivots());inverse=A.matrix_from_rows_and_columns(rowpiv,colpiv).inverse()
    if inverse*A.matrix_from_rows_and_columns(rowpiv,colpiv)!=matrix.identity(K,len(rowpiv)):raise ArithmeticError('third source infinity inverse replay')
    zeroA=M.apply_map(lambda f:at(f,0)).change_ring(K)/v**2-matrix.identity(K,dim);zerorows=list(zeroA.transpose().pivots());zerocols=list(zeroA.pivots());zeroinverse=zeroA.matrix_from_rows_and_columns(zerorows,zerocols).inverse()
    linidx=[i for i,r in enumerate(residual['records']) if r['kind']=='linear'];Fl=residual['flux_matrix'].matrix_from_rows(linidx);Hl=residual['relation_matrix'].matrix_from_rows(linidx);Dl=residual['derivative_matrix'].matrix_from_rows(linidx);facepiv=list(Dl.transpose().pivots());faceinverse=Dl.matrix_from_rows(facepiv).inverse();joint=residual['report']['joint_second_face_coordinates'];rows=[];fluxes=[];records=[]
    for row,sourcebasis in enumerate(second['physical_retained_basis'].rows()):
        original=sourcebasis*M3;t=vector(L,original);flux=vector(L,dim)
        degree=max(int(f.numerator().degree()-f.denominator().degree()) for f in t if f) if any(t) else -1
        if degree>1:raise ArithmeticError('third source needs additional polynomial chart degree'+str(degree))
        if degree==1:
            lead=vector(K,[f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()-f.denominator().degree()==1 else 0 for f in t]);weights=vector(K,[lead[j] for j in colpiv])*inverse;C=vector(K,dim)
            for i,c in zip(rowpiv,weights):C[i]=c
            if C*A!=lead:raise ArithmeticError('third source polynomial outside actual44 infinity image')
            flux=C.change_ring(L)*(Y-x0);t-=delta(flux)
        zerolead=vector(K,[K(0) if f.denominator()(0) else f.numerator()(0)/f.denominator().quo_rem(Y)[0](0) for f in t])
        if any(zerolead):
            weights=vector(K,[zerolead[j] for j in zerocols])*zeroinverse;C0=vector(K,dim)
            for i,c in zip(zerorows,weights):C0[i]=c
            if C0*zeroA!=zerolead:
                print(json.dumps(dict(phase='actual142_third_zero_class_incomplete',basis_index=row,nonzero_obstruction_coordinates=[i for i,c in enumerate(C0*zeroA-zerolead) if c])),flush=True)
                save(dict(basis_index=row,original=original,reduced=t,zero_obstruction=C0*zeroA-zerolead,partial_records=records),str(OUT/(stem+'_third_zero_class_incomplete_'+suffix+'.sobj')))
                raise ArithmeticError('third source zero residue outside actual44 image; enlarge chart')
            piece=C0.change_ring(L)*(L(1)/Y-1/x0);flux+=piece;t-=delta(piece)
        coefficients=[]
        for shape in range(4):
            for f in t:
                if shape==0:c=f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()==f.denominator().degree() else K(0)
                elif shape==1:c=K(0) if f.denominator()(p) else f.numerator()(p)/f.denominator().quo_rem(Y-p)[0](p)
                elif shape==3:c=at(f*(Y-s)**2,s)
                else:
                    c2=at(f*(Y-s)**2,s);g=f-L(c2)/(Y-s)**2;c=K(0) if g.denominator()(s) else g.numerator()(s)/g.denominator().quo_rem(Y-s)[0](s)
                coefficients.append(c)
        coeff=vector(K,coefficients)
        if coeff.change_ring(L)*second['physical_ambient_basis']!=t:
            error=t-coeff.change_ring(L)*second['physical_ambient_basis'];profiles=[dict(coordinate=i,numerator_degree=int(f.numerator().degree()),denominator_factors=[dict(coefficients=list(map(str,p.list())),multiplicity=int(m)) for p,m in f.denominator().factor()]) for i,f in enumerate(error) if f]
            print(json.dumps(dict(phase='actual142_third_chart_incomplete',basis_index=row,profiles=profiles)),flush=True)
            save(dict(basis_index=row,original=original,reduced=t,coefficients=coeff,undeclared_error=error,partial_records=records),str(OUT/(stem+'_third_chart_incomplete_'+suffix+'.sobj')))
            raise ArithmeticError('third source has undeclared residual pole/degree')
        derivative=vector(K,[at(flux[j].derivative(),x0) for j in joint]);repair=vector(K,len(joint)) if args.unrestricted_upper else (-derivative)*faceinverse;fullrepair=vector(K,Fl.nrows())
        for i,w in zip(facepiv,repair):fullrepair[i]=w
        flux+=fullrepair.change_ring(L)*Fl;coeff-=fullrepair*Hl
        newrow=coeff*second['projection'];flux+=coeff.change_ring(L)*second['quotient_flux_correction']
        if original!=delta(flux)+newrow.change_ring(L)*second['physical_retained_basis']:raise ArithmeticError('third actual complete44 source replay')
        if any(at(f,x0) for f in flux) or (not args.unrestricted_upper and any(at(flux[j].derivative(),x0) for j in joint)):raise ArithmeticError('third quotient loses actual second-face double zero')
        rows.append(newrow);fluxes.append(flux);records.append(dict(basis_index=row,original_source44=original,second_axis_correction_flux44=flux,retained142_coefficients=newrow,exact_actual44_source_identity=True))
        if row%16==0:print(json.dumps(dict(phase='actual142_third_source_row',row=row,seconds=time.perf_counter()-start)),flush=True)
    T3=matrix(K,rows);G3=matrix(L,fluxes);denominators={str(f.denominator()) for f in T3.list() if f};lower_poles=[d for d in denominators if not K.ring()(d)(*[v,N,K(1)] if args.formal else [K(1)])] if False else []
    report=dict(actual_complete_firstquotient_source=True,original_first_quotient_dimension=dim,complete_physical_source_metadata_retained=True,second_quotient_dimension=T3.nrows(),exact_original44_third_transport_rows=len(records),exact_coordinate_replays=len(records)*dim,all_physical_firstaxis_corrections_retained_by_recipe=True,all_second_joint_face_double_zeros_preserved=not args.unrestricted_upper,upper_derivative_defects_retained=args.unrestricted_upper,characteristic_zero=args.formal,finite_sum_boundaries_open=True,fixed_original_Ahat_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connection=T3,second_axis_flux=G3,original44_rows=records,original44_connection=M3,firstaxis_correction_recipe='shift_k3(sourcecoeff)*firstaxis_F3 - shift_k2(secondflux44)*firstaxis_F2',report=report),str(OUT/(stem+('_unrestricted_third_transport_' if args.unrestricted_upper else '_third_transport_')+suffix+'.sobj')));(OUT/(stem+('_unrestricted_third_transport_' if args.unrestricted_upper else '_third_transport_')+suffix+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
