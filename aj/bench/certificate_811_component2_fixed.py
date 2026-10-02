"""Fixed actual Ahat search in the coupled0/2 source quotient.

v,N are specialized; X2,X3 stay formal.  Exact source partial fractions,
both triangular cross blocks and both correction-flux charts are retained.
A failed residual ansatz is not nonexistence or nonannihilation.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--full-replay',action='store_true')
    args=ap.parse_args();start=time.perf_counter();prime=1000003;F=GF(prime);v=F(2);N=F(3)
    P=PolynomialRing(F,'X3');Y=P.gen();K=P.fraction_field();R=PolynomialRing(K,'X2');X=R.gen();L=R.fraction_field()
    Q=PolynomialRing(F,'X2');U=Q.gen();H=Q.fraction_field()
    source=load(str(OUT/'axis1_source_reduction_formal_colors14.sobj'))
    fiber=load(str(OUT/'axis3_fixed_scalar_fiber_v2_N3_p1000003.sobj'))
    cut=load(str(OUT/'component2_cut_quotient.sobj'));third=load(str(OUT/'component2_third_chart.sobj'))
    color=load(str(OUT/'component2_color_separable.sobj'))
    def coefficient(f):
        def poly(p):return sum((F(c)*v**e[0]*N**e[1] for e,c in p.dict().items()),F(0))
        return poly(f.numerator())/poly(f.denominator())
    def source2(f):
        def poly(p):return sum((F(c)*v**e[0]*N**e[1]*U**e[2] for e,c in p.dict().items()),Q(0))
        return H(poly(f.numerator()))/poly(f.denominator())
    def horizontal(f):return L(R(f.numerator().list()))/R(f.denominator().list())
    def vertical(f):return K(P(f.numerator().list()))/P(f.denominator().list())
    def embed(f):
        def poly(p):return sum((F(c)*v**e[0]*N**e[1]*X**e[2]*K(Y)**e[3] for e,c in p.dict().items()),L(0))
        return poly(f.numerator())/poly(f.denominator())
    def third_embed(f):
        def poly(p):return sum((F(c)*v**e[0]*N**e[1]*Y**e[2] for e,c in p.dict().items()),P(0))
        return K(poly(f.numerator()))/poly(f.denominator())
    def scalar(f):
        try:return F(f)
        except (TypeError,ValueError):return F(f.numerator()(F(0)))/f.denominator()(F(0))
    a=list(map(scalar,fiber['operator_coefficients']));gamma=list(map(scalar,fiber['scalar_color_prefactors']))
    operator_path=ROOT/'out/qholo/8_11_ahat.json';operator_bytes=operator_path.read_bytes();operator=json.loads(operator_bytes)
    operator_sha=hashlib.sha256(operator_bytes).hexdigest()
    if operator_sha!=fiber['report']['target_sha256']:raise ArithmeticError('fixed original Ahat digest mismatch')
    q=v**(-2);qq=N**(-2);powers_q={e:q**e for e in {row[2] for row in operator['coefficients']}};powers_Q={j:qq**j for j in {row[1] for row in operator['coefficients']}}
    direct_a=[F(0)]*14
    for b,j,e,c in operator['coefficients']:direct_a[b]+=F(c)*powers_Q[j]*powers_q[e]
    if direct_a!=a:raise ArithmeticError('saved original Ahat specialization differs from direct stored terms')
    M=cut['blocks'][0].apply_map(embed).change_ring(L)
    T=third['third_axis_chart_connection'].apply_map(third_embed).change_ring(K)
    p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def at(f,z):return f.numerator()(z)/f.denominator()(z)
    def residue(f,z):
        if f.denominator()(z):return f.parent().ring().base_ring()(0)
        d,rem=f.denominator().quo_rem(f.parent().ring().gen()-z)
        if rem or not d(z):raise ArithmeticError('source/remainder has repeated unrecorded moving pole')
        return f.numerator()(z)/d(z)
    def infinity(f):
        if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('unrecorded source infinity degree')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if \
            f.numerator().degree()==f.denominator().degree() else f.parent().ring().base_ring()(0)
    def shifted(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def difference2(b):return b.apply_map(shifted)*M-b
    Mi=M.apply_map(infinity).change_ring(K);Rp=M.apply_map(lambda f:residue(f,p)).change_ring(K)
    Rn=M.apply_map(lambda f:residue(f,N**2)).change_ring(K)
    S2=M.apply_map(lambda f:at(f*(X-s)**2,s)).change_ring(K)
    S1=M.apply_map(lambda f:at((f*(X-s)**2).derivative(),s)).change_ring(K)
    if M!=Mi.change_ring(L)+Rp.change_ring(L)/(X-p)+Rn.change_ring(L)/(X-N**2)+S1.change_ring(L)/(X-s)+S2.change_ring(L)/(X-s)**2:
        raise ArithmeticError('actual coupled second connection decomposition failed')
    neg={j:vector(K,4) for j in range(2,15)};pos={j:vector(K,4) for j in range(2,14)};rc=vector(K,4);proofs=[]
    def add_source(f,weight,state,r,ell):
        nonlocal rc
        constants=F(infinity(f));residues={}
        for kind,points in [('negative',[(j,1/(v**(2*j)*N**2)) for j in range(2,15)]),
                            ('positive',[(j,v**(2*j)*N**2) for j in range(2,14)])]:
            for j,z in points:
                c=F(residue(f,z))
                if c:residues[(kind,j)]=c
        rebuilt=H(constants)
        for (kind,j),c in residues.items():
            z=1/(v**(2*j)*N**2) if kind=='negative' else v**(2*j)*N**2
            rebuilt+=H(c)/(U-z)
        if rebuilt!=f:raise ArithmeticError('actual color branch source partial fraction failed')
        rc[state]+=weight*constants
        for (kind,j),c in residues.items():(neg if kind=='negative' else pos)[j][state]+=weight*c
        proofs.append(dict(color=r,branch=ell,source_coordinate=state,source=f,weight=weight,
                           constants=constants,residues=residues,exact_univariate_source_identity=True))
    fr=H(1)
    for r,rec in enumerate(source['source_reductions']):
        if r:fr*=H(v**(2*r)*N**2-U)/(v**(2*r+2)*N**2*U-1)
        for j,c in enumerate(rec['remainder']):
            h=source2(c)*fr;add_source(h,a[r]*gamma[r]*vertical(fr),j,r,None)
            for ell in range(r):
                gp=color['diagonal_one_index_products'][ell]
                def gp_poly(pol):return Q([coefficient(z) for z in pol.list()])
                product=H(gp_poly(gp.numerator()))/gp_poly(gp.denominator())
                weight=a[r]*gamma[r]*coefficient(color['prefactors'][ell])*vertical(fr*product)
                add_source(h*product,weight,j+2,r,ell)
        print(json.dumps(dict(phase='actual_component2_source_column',color=r,exact_branch_checks=len(proofs),seconds=time.perf_counter()-start)),flush=True)
    initial_neg={j:vector(K,c) for j,c in neg.items()};initial_pos={j:vector(K,c) for j,c in pos.items()};initial_rc=vector(K,rc)
    rb=vector(K,neg[2]);rs1=vector(K,4);rs2=vector(K,4);pieces=[]
    def updates(C,alpha):
        nonlocal rc,rb,rs1,rs2
        hp=1/(v**2*p-alpha)-1/(x0-alpha);hs=1/(v**2*s-alpha)-1/(x0-alpha)
        rb-=hp*C*Rp;rs1-=hs*C*S1-v**2/(v**2*s-alpha)**2*C*S2;rs2-=hs*C*S2
        rc-=C/(x0-alpha)*(matrix.identity(K,4)-Mi)
        if any(C*Rn):
            # Its shifted flux value at N² is zero, so the simple pole cancels.
            if 1/(v**2*N**2-alpha)-1/(x0-alpha):raise ArithmeticError('upper pole cancellation failed')
    for j in range(14,2,-1):
        beta=1/(v**(2*j)*N**2);evaluated=M.apply_map(lambda f:at(f,beta)).change_ring(K)
        C=v**2*neg[j]*evaluated.inverse()
        if C/v**2*evaluated!=neg[j]:raise ArithmeticError('negative residue equation failed')
        if j==3:rb+=C
        else:neg[j-1]+=C
        alpha=v**2*beta;updates(C,alpha);pieces.append(dict(kind='negative',orbit_index=j,flux_pole=alpha,C=C))
    for j in range(13,1,-1):
        alpha=v**(2*j)*N**2;beta=alpha/v**2;C=-pos[j]
        created=C/v**2*M.apply_map(lambda f:at(f,beta)).change_ring(K)
        if j==2:
            if any(created):raise ArithmeticError('positive orbit creates unresolved upper face pole')
        else:pos[j-1]-=created
        updates(C,alpha);pieces.append(dict(kind='positive',orbit_index=j,flux_pole=alpha,C=C))
    remainder2=rc.change_ring(L)+rb.change_ring(L)/(X-p)+rs1.change_ring(L)/(X-s)+rs2.change_ring(L)/(X-s)**2
    source_total=initial_rc.change_ring(L)
    for j,C in initial_neg.items():source_total+=C.change_ring(L)/(X-1/(v**(2*j)*N**2))
    for j,C in initial_pos.items():source_total+=C.change_ring(L)/(X-v**(2*j)*N**2)
    flux2=sum((piece['C'].change_ring(L)*(L(1)/(X-piece['flux_pole'])-1/(x0-piece['flux_pole'])) for piece in pieces),vector(L,4))
    if args.full_replay and source_total!=difference2(flux2)+remainder2:raise ArithmeticError('full exact original secondaxis source replay failed')
    target3=vector(K,[row[state+j] for state in [0,2] for row in [rc,rb,rs1,rs2] for j in range(2)]+[K(0),K(0)])
    report=dict(knot='8_11',components=[0,2],prime=prime,parameters=dict(v=2,N=3),formal_indices=['X2','X3'],
        target_sha256=fiber['report']['target_sha256'],source_original_Ahat_retained=True,
        original_Ahat_terms_independently_specialized=len(operator['coefficients']),
        exact_source_branch_checks=len(proofs),second_axis_orbit_pieces=len(pieces),
        second_axis_full_rational_replay=args.full_replay,third_axis_chart_dimension=18,
        characteristic_zero_proved=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False)
    payload=dict(report=report,source_proofs=proofs,initial_partial_fractions=dict(negative=initial_neg,positive=initial_pos,constant=initial_rc),
        second_axis_connection=M,second_axis_source=source_total,second_axis_flux=flux2,second_axis_flux_pieces=pieces,
        second_axis_remainder=remainder2,third_axis_target=target3,third_axis_connection=T,
        original_correction_artifacts=['component2_cut_quotient.sobj','component2_third_chart.sobj'])
    save(payload,str(OUT/'component2_fixed_second_fiber.sobj'))
    print(json.dumps(dict(phase='actual_component2_second_axis_complete',report=report,seconds=time.perf_counter()-start)),flush=True)
    def shift3(f):return K(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def difference3(b):return b.apply_map(shift3)*T-b
    t=vector(K,target3);flux3=vector(K,18);third_pieces=[]
    for kind,indices in [('negative',range(14,2,-1)),('positive',range(13,1,-1))]:
        for j in indices:
            pole=1/(v**(2*j)*N**2) if kind=='negative' else v**(2*j)*N**2
            res=vector(F,[F(residue(f,pole)) for f in t])
            if not any(res):continue
            if kind=='negative':
                evaluated=T.apply_map(lambda f:at(f,pole)).change_ring(F);C=v**2*res*evaluated.inverse();alpha=v**2*pole
            else:C=-res;alpha=pole
            piece=C.change_ring(K)*(K(1)/(Y-alpha)-1/(x0-alpha));t-=difference3(piece);flux3+=piece
            third_pieces.append(dict(kind=kind,orbit_index=j,C=C,flux_pole=alpha))
            print(json.dumps(dict(phase='actual_component2_third_orbit',kind=kind,j=j,seconds=time.perf_counter()-start)),flush=True)
    const=vector(F,[F(infinity(f)) for f in t]);C=x0*const
    residual_flux=C.change_ring(K)*(K(1)/Y-1/x0)
    defect=t-difference3(residual_flux)
    normalized_succeeded=not any(defect);constant_flux=vector(K,18);constant_checks=[]
    if not normalized_succeeded and not any(defect[:8]):
        top=T.submatrix(8,8,10,10);lam=top[0,0]
        if top!=lam*matrix.identity(K,10):raise ArithmeticError('actual top third chart not scalar')
        rn=F(residue(lam,N**2))
        for j in range(8,18):
            if not defect[j]:continue
            constant=-F(infinity(defect[j]))
            zero=v**2*N**2*(F(residue(defect[j],N**2))/rn-constant) if rn else F(0)
            piece=vector(K,18);piece[j]=K(constant)+K(zero)/Y
            exact=difference3(piece)[j]==defect[j]
            constant_checks.append(dict(coordinate=j,constant=constant,zero=zero,exact_identity=exact))
            if exact:constant_flux+=piece
        defect-=difference3(constant_flux)
    succeeded=not any(defect)
    residual_flux+=constant_flux
    if succeeded and target3!=difference3(flux3+residual_flux):raise ArithmeticError('full exact thirdaxis identity failed')
    # Retaining an ambient chart does not quotient out homogeneous flux
    # relations.  Here M22(0)=v²I, so every upper-normalized second-axis
    # zero-orbit row gives an exact constant/self1/self2 chart relation.
    top_infinity=Mi.submatrix(2,2,2,2)
    returned_top=x0*vector(K,[defect[8],defect[9]])*(matrix.identity(K,2)-top_infinity).inverse()
    returned_coefficients=vector(K,[K(0),K(0),returned_top[0],returned_top[1]])
    returned_flux=returned_coefficients.change_ring(L)*(L(1)/X-1/x0)
    basic=[L(1),1/(X-p),1/(X-s),1/(X-s)**2]
    represented=vector(L,4)
    for state,offset in [(0,0),(2,8)]:
        for group,pol in enumerate(basic):
            for j in range(2):represented[state+j]+=L(defect[offset+2*group+j])*pol
    represented[2]+=L(defect[16])/X;represented[3]+=L(defect[17])/X
    returned_relation=represented==difference2(returned_flux)
    report.update(exact_third_axis_flux_identity_verified=succeeded,zero_orbit_ansatz_succeeded=normalized_succeeded,
        upper_normalized_zero_orbit_ansatz_succeeded=normalized_succeeded,
        constant_plus_zero_flux_checks=[dict(coordinate=x['coordinate'],exact_identity=x['exact_identity']) for x in constant_checks],
        flux_upper_coefficients_vanish=not any(at(f,x0) for f in flux3+residual_flux),
        actual_upper_source_face_identification_proved=False,
        exact_returned_second_axis_relation_verified=returned_relation,
        exact_combined_two_axis_coupled_identity_verified=succeeded or returned_relation,
        returned_second_axis_flux_upper_normalized=not any(at(f,x0) for f in returned_flux),
        homogeneous_second_axis_flux_relations_retained=True,
        nonzero_residual_coordinates=sum(bool(f) for f in defect),residual_denominator_degrees=[int(f.denominator().degree()) for f in defect],
        third_axis_orbit_pieces=len(third_pieces),generic_nonexistence_proved=False,seconds=time.perf_counter()-start)
    payload.update(third_axis_flux=flux3+residual_flux,third_axis_flux_pieces=third_pieces,
        third_axis_remainder=t,residual_flux=residual_flux,residual_defect=defect,report=report)
    payload.update(constant_flux=constant_flux,constant_flux_checks=constant_checks,
        returned_second_axis_flux=returned_flux,returned_second_axis_coefficients=returned_coefficients,
        represented_third_axis_residual=represented,
        upper_flux_coefficients=[at(f,x0) for f in flux3+residual_flux],
        lower_flux_coefficients=[at(f,F(1)) for f in flux3+residual_flux])
    if args.full_replay and (succeeded or returned_relation):
        def chart_function(f):
            def poly(p):return R([third_embed(c) for c in p.list()])
            return L(poly(f.numerator()))/poly(f.denominator())
        original_basis=[row.apply_map(chart_function).change_ring(L) for row in third['chart_basis']]
        original_third=cut['blocks'][1].apply_map(embed).change_ring(L)
        b3=flux3+residual_flux
        original_b3=sum((L(c)*row for c,row in zip(b3,original_basis)),vector(L,4))
        correction2=sum((L(shift3(c))*rec['correction_flux'].apply_map(chart_function).change_ring(L)
                         for c,rec in zip(b3,third['third_axis_flux_records'])),vector(L,4))
        original_b2=flux2-correction2+returned_flux
        def shift_original3(f):
            def poly(p):return R([shift3(c) for c in p.list()])
            return L(poly(f.numerator()))/poly(f.denominator())
        actual_delta3=original_b3.apply_map(shift_original3)*original_third-original_b3
        if source_total!=difference2(original_b2)+actual_delta3:
            raise ArithmeticError('independent global original coupled two-index replay failed')
        report['independent_global_original_coupled_two_index_replay']=True
        payload.update(original_second_axis_flux=original_b2,original_third_axis_flux=original_b3,
            third_to_second_flux_correction=correction2,original_third_connection=original_third)
    else:report['independent_global_original_coupled_two_index_replay']=False
    report['seconds']=time.perf_counter()-start
    save(payload,str(OUT/'component2_fixed_coupled_fiber.sobj'))
    (OUT/'component2_fixed_coupled_fiber.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
