"""Actual full source first-quotient transports with complete physical forcing.

Use the closed firstincident4 module, tensor the two remaining vertices,
and replay every k2/k3/color row against the ACTUAL full16 weighted source.
All first-axis correction fluxes have16 physical coordinates. No omitted
state is discarded, and no source equality is inferred from a hash.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector
from certificate_811_axis_reduction import reduce_first_axis
from certificate_811_component4_firstaxis import reduce_top_axis
from certificate_811_fullincident_firstaxis import reduce_upper
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--formal',action='store_true');ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();start=time.perf_counter()
    if args.formal:
        B=PolynomialRing(QQ,names=('v','N','X2','X3'));K=B.fraction_field();v,N,Y,Z=map(K,B.gens())
    else:
        B=PolynomialRing(GF(1000003),names=('X2','X3'));K=B.fraction_field();Y,Z=map(K,B.gens());v=K(2);N=K(3)
    R=PolynomialRing(K,'X1');X=R.gen();L=R.fraction_field();network=load(str(OUT/'network_flat_state.sobj'));incident=[0,4,8,12]
    def embed(f):
        def pol(a):
            out=R(0)
            for (aa,b,c,d,e),z in a.dict().items():
                if c%2 or d%2 or e%2:raise ArithmeticError('actual source exponent not even')
                out+=K(z)*v**aa*N**b*X**(c//2)*Y**(d//2)*Z**(e//2)
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    def coefficient(f):
        if f.numerator().degree()>0 or f.denominator().degree()>0:raise ArithmeticError('actual tail coefficient depends on firstindex')
        return K(f.numerator()[0])/f.denominator()[0]
    def shift(f,d):
        if d==0:return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
        xs=[v,N,Y,Z] if args.formal else [Y,Z]
        index=(2 if d==1 else 3) if args.formal else (0 if d==1 else 1)
        if d==3:
            if not args.formal:raise ArithmeticError('fiber color shifts must keep originalN symbolic before specialization')
            index=1
        xs[index]*=v**2 if d<3 else v
        def pol(a):return R([K(c.numerator()(*xs))/c.denominator()(*xs) for c in a.list()])
        return L(pol(f.numerator()))/pol(f.denominator())
    originalM=[]
    for d,A in enumerate(network['transports']):
        scale=network['scalar_index_ratios'][d] if d<3 else network['scalar_color_ratio']
        originalM.append(A.apply_map(lambda f:embed(scale*f)).change_ring(L))
    M1=originalM[0].matrix_from_rows_and_columns(incident,incident)
    locals=network['vertex_transports'];I2=matrix.identity(L,2)
    second_incident=I2.tensor_product(locals[1][1].apply_map(embed).change_ring(L))*embed(network['scalar_index_ratios'][1])
    second_tail=locals[2][0].apply_map(embed).change_ring(L).tensor_product(I2)
    color_incident=locals[0][-1].apply_map(embed).change_ring(L).tensor_product(locals[1][-1].apply_map(embed).change_ring(L))
    color_tail=locals[2][-1].apply_map(embed).change_ring(L).tensor_product(locals[3][-1].apply_map(embed).change_ring(L))
    fr=(v**2*N**2-X)/(v**4*N**2*X-1);color_incident*=fr
    color_outside=coefficient(embed(network['scalar_color_ratio'])/fr)
    tail3=locals[2][1].apply_map(embed).change_ring(L).tensor_product(locals[3][0].apply_map(embed).change_ring(L))*embed(network['scalar_index_ratios'][2])
    tail3=tail3.apply_map(coefficient).change_ring(K)
    p=1/(v**4*N**2);s=1/v**2;basis=list(map(L,[1,1/(X-p),1,X,1/(X-p),1,1/(X-p),1/(X-s),1,X,1/(X-p),1/(X-s)]))
    states=[0,0,4,4,4,8,8,8,12,12,12,12]
    if args.chart=='boundary13':basis+=[L(1)/(X-s)**2];states+=[12]
    dimension=len(basis);baseindices=[i for i,b in enumerate(basis) if b==L(1)/(X-p)]
    incident_basis=matrix(L,dimension,4)
    for i,(b,state) in enumerate(zip(basis,states)):incident_basis[i,incident.index(state)]=b
    local_records=[];first_matrices=[];first_fluxes=[]
    for d,A in [(1,second_incident),(3,color_incident)]:
        rows=[];fluxes=[]
        for row,(b,state) in enumerate(zip(basis,states)):
            bshift=L(1)/(X-p/v**2) if d==3 and row in baseindices else b
            original=bshift*A.row(incident.index(state));flux=vector(L,4);coeff=[]
            for i in range(4):
                forced=original[i]-sum((shift(flux[j],0)*M1[j,i] for j in range(i)),L(0))
                if i==0:rec=reduce_first_axis(forced,M1[i,i],v,N,Y,3)
                elif i==1:rec=reduce_top_axis(forced,M1[i,i],v,N,3)
                else:
                    try:rec=reduce_upper(forced,M1[i,i],v,N,Y,3,keep_self=True,retain_linear=i==3,double_zero=i==3 and args.chart=='boundary13')
                    except ArithmeticError as exc:
                        print(json.dumps(dict(phase='closedincident_chart_unresolved',direction=d,basis_index=row,physical_state=incident[i],numerator_degree=int(forced.numerator().degree()),denominator=str(forced.denominator().factor()),reason=str(exc))),flush=True)
                        raise
                flux[i]=rec['flux'];coeff+=list(rec['remainder'])
            restored=vector(L,coeff)*incident_basis
            if flux.apply_map(lambda f:shift(f,0))*M1-flux+restored!=original:raise ArithmeticError('closedincident fullsource local quotient replay fails')
            rows.append(coeff);fluxes.append(flux);local_records.append(dict(direction=d,basis_index=row,source=original,flux=flux,coefficients=coeff,exact_identity=True))
        first_matrices.append(matrix(K,rows));first_fluxes.append(matrix(L,fluxes))
    T2=first_matrices[0].tensor_product(second_tail.apply_map(coefficient).change_ring(K))
    T3=matrix.identity(K,dimension).tensor_product(tail3)
    Tn=color_outside*first_matrices[1].tensor_product(color_tail.apply_map(coefficient).change_ring(K))
    physical_basis=matrix(L,4*dimension,16)
    for i in range(dimension):
        for tail in range(4):
            for a,state in enumerate(incident):physical_basis[4*i+tail,state+tail]=incident_basis[i,a]
    flux2=first_fluxes[0].tensor_product(second_tail)
    flux3=matrix(L,4*dimension,16)
    fluxn=color_outside*first_fluxes[1].tensor_product(color_tail)
    full_fluxes=[flux2,flux3,fluxn];transports=[T2,T3,Tn];physical_records=[];replays=0
    for d,T,F in zip([1,2,3],transports,full_fluxes):
        for row in range(4*dimension):
            # Fibercolor must substituteN before specializing: shapes only
            # involvep and can use the same explicit change as localabove.
            if d==3 and not args.formal:
                shifted_row=physical_basis.row(row)
                q=row//4
                if q in baseindices:
                    shifted_row=vector(L,16);shifted_row[states[q]+row%4]=L(1)/(X-p/v**2)
            else:shifted_row=physical_basis.row(row).apply_map(lambda f:shift(f,d))
            original=shifted_row*originalM[d]
            difference=F.row(row).apply_map(lambda f:shift(f,0))*originalM[0]-F.row(row)
            restored=T.row(row).change_ring(L)*physical_basis
            if original!=difference+restored:raise ArithmeticError(f'actualfull16 source quotient relation fails direction{d} row{row}')
            upper_factors=[];lower_values=[]
            x0=v**2*N**2
            for coordinate,f in enumerate(F.row(row)):
                order=2 if coordinate//4==3 and args.chart=='boundary13' else 1
                factor=f/L((X-x0)**order)
                if not factor.denominator()(x0):raise ArithmeticError('physical flux upper factor is singular')
                upper_factors.append(dict(original_tensor_coordinate=coordinate,normalization_order=order,factor=factor,regular_at_upper=True))
                if not f.denominator()(1):raise ArithmeticError('physical flux lower value has a pole; explicit guard needed')
                lower_values.append(K(f.numerator()(1))/f.denominator()(1))
            physical_records.append(dict(direction=d,basis_index=row,original_full16_row=original,first_axis_correction_flux_full16=F.row(row),retained_full16_row=restored,upper_factors=upper_factors,lower_flux_values=lower_values,exact_actual_full16_identity=True))
            replays+=16
    report=dict(knot='8_11',closedincident_coordinates=incident,firstincident_quotient_dimension=dimension,
        actual_full16_quotient_dimension=4*dimension,formal_parameters=['v','N','X1','X2','X3'] if args.formal else ['X1','X2','X3'],
        chart_version=args.chart+'.positive_leaf_constant_base_self.v1',positive_leaf_X2_minus1_division_used=False,
        characteristic_zero=args.formal,joint_top_flux_doublezero=args.chart=='boundary13',lower_face_nonzero_flux_entries=sum(bool(c) for rec in physical_records for c in rec['lower_flux_values']),exact_closedincident_local_rows=len(local_records),
        exact_actual_full16_source_rows=len(physical_records),exact_actual_source_coordinate_replays=replays,
        all_actual_original16_forcing_carried=True,higher_source_discarded=False,
        fixed_Ahat_target_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem='fullincident_'+args.chart+'_quotient_'+('formal' if args.formal else 'fiber')
    save(dict(field=K,incident_connection=M1,incident_basis=incident_basis,physical_full16_basis=physical_basis,
        actual_full16_transports=originalM,transports=transports,first_axis_physical_fluxes=full_fluxes,
        firstincident_matrices=first_matrices,local_records=local_records,physical_records=physical_records,report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
