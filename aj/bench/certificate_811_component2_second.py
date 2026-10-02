"""Small exact second-axis chart for the actual separated middle-top state.

Derive partial fractions and normalized moving-pole flux identities from
the source quotient.  Preserve the untouched third-axis scalar connection
and both triangular cross blocks.  No fixed target zero is assumed.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector,lcm,factorial
from certificate_811_local import OUT


def main():
    start=time.perf_counter();cut=load(str(OUT/'component2_cut_quotient.sobj'))
    P=PolynomialRing(QQ,names=('v','N','beta'));K=P.fraction_field()
    v,N,beta=map(K,P.gens());R=PolynomialRing(K,'X2');X=R.gen();L=R.fraction_field()
    def embed(f):
        return L(f.numerator()(v,N,X,L(1)))/f.denominator()(v,N,X,L(1))
    M=cut['top_second_connection'].apply_map(embed).change_ring(L)
    den=lcm([f.denominator() for f in M.list()]);poles=[]
    for factor,power in den.factor():
        if factor.degree()!=1:raise ArithmeticError('second top chart has nonlinear pole')
        poles.append((-factor[0]/factor[1],int(power)))
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def difference(b):return b.apply_map(shift)*M-b
    infinity=matrix(K,2,2);jets=[]
    for a,power in poles:
        coeffs=[]
        for order in range(power,0,-1):
            # Coefficient of (X-a)^(-order) in the original connection.
            derivative=power-order
            coeffs.append(M.apply_map(lambda f:at((f*(X-a)**power).derivative(derivative),a)/
                                     factorial(derivative)).change_ring(K))
        jets.append(dict(pole=a,power=power,coefficients=coeffs))
    reconstructed=matrix(L,2,2)
    for data in jets:
        for i,C in enumerate(data['coefficients']):
            reconstructed+=C.change_ring(L)/(X-data['pole'])**(data['power']-i)
    polynomial=M-reconstructed
    if any(f.denominator().degree() or f.numerator().degree()>0 for f in polynomial.list()):
        raise ArithmeticError('top second connection has nonconstant polynomial part')
    infinity=polynomial.apply_map(lambda f:at(f,K(0))).change_ring(K)
    if M!=infinity.change_ring(L)+reconstructed:raise ArithmeticError('partial fraction replay failed')
    x0=v**2*N**2;alpha=v**2*beta;universal=[]
    for coord in range(2):
        C=vector(K,[int(j==coord) for j in range(2)])
        flux=C.change_ring(L)*(L(1)/(X-alpha)-1/(x0-alpha))
        moving=C/v**2*M.apply_map(lambda f:at(f,beta)).change_ring(K)
        previous=-C;constant=C/(x0-alpha)*(matrix.identity(K,2)-infinity)
        residual=constant.change_ring(L)+moving.change_ring(L)/(X-beta)+previous.change_ring(L)/(X-alpha)
        source_jets=[]
        for data in jets:
            a,power=data['pole'],data['power'];rows=[]
            # Taylor product of shifted pole flux with each connection jet.
            for order in range(power,0,-1):
                row=vector(K,2)
                for t,Cmat in enumerate(data['coefficients']):
                    pole_order=power-t;derivative=pole_order-order
                    if derivative<0:continue
                    scalar=(1/(v**2*a-alpha)-1/(x0-alpha)) if derivative==0 else \
                        (-v**2)**derivative/(v**2*a-alpha)**(derivative+1)
                    row+=scalar*C*Cmat
                rows.append(row);residual+=row.change_ring(L)/(X-a)**order
            source_jets.append(dict(pole=a,power=power,coefficients=rows))
        if difference(flux)!=residual:raise ArithmeticError('universal moving-pole flux replay failed')
        universal.append(dict(coordinate=coord,flux=flux,moving=moving,previous=previous,
            constant=constant,jets=source_jets,remainder=residual))
    report=dict(knot='8_11',component=2,formal_parameters=['v','N','beta'],second_axis_matrix_size=2,
        exact_connection_partial_fraction_replay=True,exact_universal_moving_pole_flux_identities=2,
        pole_multiplicities=[j['power'] for j in jets],pole_locations=[str(j['pole']) for j in jets],
        infinity_connection=[str(f) for f in infinity.list()],
        infinity_connection_square_zero=infinity**2==matrix(K,2,2),
        determinant_numerator_factors=str(M.det().numerator().factor()),
        determinant_denominator_factors=str(M.det().denominator().factor()),
        zero_orbit_map_rank=int((M.apply_map(lambda f:at(f,K(0))).change_ring(K)/v**2-matrix.identity(K,2)).rank()),
        remaining_moving_orbit_anchor='1/(v^4*N^2) is a determinant zero, despite not being a connection pole',
        normalized_flux_creates_no_N_squared_pole=all(not any(row) for item in universal for data in item['jets']
                                                     if data['pole']==N**2 for row in data['coefficients']),
        ambient_remainder_dimension=2*(1+sum(j['power'] for j in jets)),
        second_axis_chart_independent_X3=True,third_axis_top_connection_scalar=True,
        original_cross_and_correction_artifact='component2_cut_quotient.sobj',
        fixed_Ahat_conditions_checked=False,full16_state_flux_found=False,boundaries_certified=False,
        ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connection=M,connection_infinity=infinity,connection_jets=jets,
              universal_flux=universal,report=report),str(OUT/'component2_second_chart.sobj'))
    (OUT/'component2_second_chart.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
