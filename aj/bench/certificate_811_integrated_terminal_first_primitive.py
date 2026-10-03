"""Two genuine first-axis primitives for the actual terminal16 constraints.

Reduce the actual negative single-term channel before searching. Each
candidate retains the positive-leaf2 state, zero lower trace and true child
coefficient. This bounded pilot is finite-field only; no constraint is
assumed to vanish and no singular incident matrix is evaluated alone.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector,lcm
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--extended',action='store_true')
    ap.add_argument('--char0',action='store_true',help='check the compact finite-field support profile over QQ(v,N)')
    args=ap.parse_args();started=time.perf_counter();paths=[OUT/'fullincident_boundary13_quotient_formal.sobj',
        OUT/'actual_integrated_second_terminal_relations.sobj',OUT/'actual_integrated_terminal_constraint.sobj']
    local,point,stable=[load(str(p)) for p in paths]
    if args.char0:
        if not args.extended:raise ValueError('characteristic-zero reconstruction uses the compact extended support profile')
        F=PolynomialRing(QQ,['v','N']).fraction_field();v,N=map(F,F.ring().gens())
    else:F=GF(1000003);v=F(4);N=v**2
    q=v**2;e=N**2;x0=q*e;s=1/q;p=1/(v**4*e)
    R=PolynomialRing(F,'X');K=R.fraction_field();X=K(R.gen())
    def coefficient(f):
        def poly(a):return sum((F(c)*v**i*N**j*e**y for (i,j,y,z),c in a.dict().items()),F(0))
        f=local['field'](f);return poly(f.numerator())/poly(f.denominator())
    def nested(f):
        def poly(a):return R([coefficient(c) for c in a.list()])
        return K(poly(f.numerator()))/poly(f.denominator())
    def at(f,x):
        d=f.denominator()(x)
        if not d:raise ArithmeticError('terminal primitive has an uncanceled evaluated guard')
        return F(f.numerator()(x))/d
    def shift(f):return K(f.numerator()(q*X))/f.denominator()(q*X)
    M=local['incident_connection'].apply_map(nested).change_ring(K)
    E=point['negative_single_term_embedding'].apply_map(nested).change_ring(K)
    Meff=(M*E).matrix_from_rows([0,2])
    if E.apply_map(shift)*Meff!=M*E:raise ArithmeticError('actual negative terminal first-axis coefficient bridge fails')
    mapped=point['mapped_first_integrand_rows'].apply_map(nested).change_ring(K)
    G4=stable['stages'][0]['generator'].apply_map(coefficient).change_ring(F)
    for i in [0,2]:
        if any(G4[i,j] for j in range(1,16,2)) or any(G4[i+1,j] for j in range(0,16,2)):
            raise ArithmeticError('terminal constraints do not preserve the two actual final-leaf states')
        if G4.row(i)[::2]!=G4.row(i+1)[1::2]:raise ArithmeticError('two tensor constraint copies differ')
    G=G4.matrix_from_rows_and_columns([0,2],list(range(0,16,2)))
    target=G[:,:7].change_ring(K)*mapped.matrix_from_rows(point['pivot_indices'])
    diff=v-1/v;qi=lambda a:(a-1/a)/diff
    leafTop=v**4*N**4*qi(v**3*N**2);negativeTop=-v**(-2)*N**(-2)*qi(v**3*N**2)*qi(v*N**2)
    endpointColumn=vector(F,[1/(leafTop*negativeTop),1/leafTop,1/negativeTop,1])
    lowerR=- (v**6*N**4-1)/(v**4*N**2*(v**2*N**2-e));positiveTop=v**2*(v**6*N**4-1)/(v**2-1)
    lowerE=matrix(F,[[-1/(q-1),q/(q-1)],[-lowerR/(q-1),lowerR*q/(q-1)],
                    [0,positiveTop],[0,lowerR*positiveTop]])
    D=(v**2*X-1)**2*(e-X)*(v**4*e*X-1)/(v**4*e*X**2*diff**4)
    records=[];attempts=[]
    for row in range(2):
        found=None
        for self_order in ([2] if args.extended else range(3)):
            if found:break
            for base_order in ([1] if args.extended else range(2)):
                if found:break
                Q=(X-s)**self_order*(X-p)**base_order
                if args.extended:Q*=X
                for degree in ([4] if args.char0 else range(13 if args.extended else 7)):
                    physical=[];equations=[];boundary=[]
                    for coordinate in (range(4) if args.extended else [0,3]):
                        support_degree=([[4,0,4,0],[-1,-1,4,0]][row][coordinate] if args.char0 else degree)
                        for d in range(support_degree+1):
                            b=vector(K,4);b[coordinate]=X**d/Q
                            if args.extended:b[coordinate]*=X-x0
                            else:
                                b[coordinate]*=X-1
                                if coordinate==0:b[coordinate]*=X-x0
                            eff=b*E;physical.append(b);equations.append(eff.apply_map(shift)*Meff-eff)
                            if args.extended:
                                lo=b.apply_map(lambda f:at(f,F(1))).change_ring(F)*lowerE
                                canonical=(b.apply_map(shift)*M).dot_product(endpointColumn.change_ring(K))
                                birth=at(canonical,e)*qi(v*N)**2/qi(v**2*N**2)
                                boundary.append(list(lo)+[birth])
                    common=lcm([f.denominator() for r in equations+[target.row(row)] for f in r])
                    polys=[vector(R,[R(f*common) for f in r]) for r in equations];rhs=vector(R,[R(f*common) for f in target.row(row)])
                    width=1+max([f.degree() for r in polys+[rhs] for f in r]);A=matrix(F,[[f[j] for f in r for j in range(width)]+(boundary[i] if args.extended else []) for i,r in enumerate(polys)]);t=vector(F,[f[j] for f in rhs for j in range(width)]+([0,0,G[row,7]] if args.extended else []))
                    try:weights=A.transpose().solve_right(t)
                    except ValueError:
                        attempts.append(dict(row=row,self_order=self_order,base_order=base_order,degree=degree,found=False));continue
                    b=sum((c*phi for c,phi in zip(weights,physical)),vector(K,4));eff=b*E
                    if eff.apply_map(shift)*Meff-eff!=target.row(row):raise ArithmeticError('terminal first primitive literal row replay fails')
                    lower=b.apply_map(lambda f:at(f,F(1))).change_ring(F)*lowerE
                    canonical=(b.apply_map(shift)*M).dot_product(endpointColumn.change_ring(K))
                    birth=at(canonical,e)*qi(v*N)**2/qi(v**2*N**2)
                    upper=(b.apply_map(shift)*M).apply_map(lambda f:at(f,e)).change_ring(F)
                    c=b.apply_map(shift)/D
                    if any(lower) or birth!=G[row,7]:
                        attempts.append(dict(row=row,self_order=self_order,base_order=base_order,degree=degree,found=True,lower_zero=not any(lower),birth_matches=birth==G[row,7]));continue
                    if any(not f.denominator()(e) for f in c):
                        attempts.append(dict(row=row,self_order=self_order,base_order=base_order,degree=degree,found=True,endpoint_c_regular=False));continue
                    found=dict(row=row,physical_flux4=b,shifted_flux4=b.apply_map(shift),divided_shifted_flux4=c,
                        actual_negative_terminal_embedding4x2=E,actual_first_connection4x4=M,effective_first_connection2x2=Meff,
                        actual_terminal_constraint_first_row2=target.row(row),actual_terminal_constraint_child=G[row,7],
                        canonical_contracted_first_upper4=upper,canonical_contracted_first_upper_scalar=canonical,upper_single_term_joint_top_column4=endpointColumn,
                        actual_child_coefficient=birth,actual_lower_contraction2=lower,
                        self_order=self_order,base_order=base_order,numerator_degree=degree,
                        original_shifted_preproduct_D=D,endpoint_divided_shift_regular=True)
                    break
        if found:records.append(found)
        else:records.append(dict(row=row,found=False))
    report=dict(status='actual_terminal_two_first_primitive_char0' if args.char0 else 'actual_terminal_two_first_primitive_pilot',
        n=None if args.char0 else 2,k2='n' if args.char0 else 2,k3='irrelevant factored final-leaf tensor' if args.char0 else 0,
        v='formal' if args.char0 else 4,N='independent formal' if args.char0 else 16,prime=None if args.char0 else 1000003,
        original_negative_channel_reduced_before_search=True,exact_effective_first_matrix_coordinate_replays=8,
        constraints_found=sum('physical_flux4' in r for r in records),total_scalar_constraints=2,
        original_true_child_and_zero_lower_retained=True,canonical_upper_contracted_before_evaluation=True,
        extended_all_four_component_and_contracted_boundary_linear_constraints=args.extended,
        characteristic_zero=args.char0,kernel_source_constraint_proved=False,ann_all_proved=False,
        sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],seconds=time.perf_counter()-started)
    stem='actual_integrated_terminal_two_first_primitive_char0' if args.char0 else 'actual_integrated_terminal_two_first_primitive_n2'+('_extended' if args.extended else '')
    path=OUT/(stem+'.sobj');temporary=OUT/(stem+'_writing.sobj')
    if path.exists():raise ValueError('preserve immutable terminal primitive pilot')
    payload=dict(records=records,attempts=attempts,report=report,original_first_connection4x4=M,
        actual_negative_terminal_embedding4x2=E,effective_first_connection2x2=Meff,
        actual_terminal_scalar_constraints2x8=G,actual_terminal_first_integrand_rows2x2=target,
        actual_lower_first_embedding4x2=lowerE,upper_single_term_joint_top_column4=endpointColumn,
        original_shifted_preproduct_D=D);save(payload,str(temporary))
    if load(str(temporary))!=payload:raise ArithmeticError('terminal primitive atomic literal readback fails')
    temporary.replace(path);report.update(artifact=dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),bytes=path.stat().st_size),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
