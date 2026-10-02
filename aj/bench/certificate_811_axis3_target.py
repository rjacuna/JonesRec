"""Clear all scalar target defects and replay via exact ZZ[T] Kronecker maps.

Each target is an integer polynomial sum of products in U=v²,Y=N².
A single stride exceeding every target U-degree makes the map injective.
No sampled parameter values, modular fields, or rational target expansion
are used by the replay. All circuit factors, degree/L1 bounds and original
rational denominators are saved for an independent kernel checker.
This remains a scalar interior certificate, with source/profile/full-state
and boundary obligations explicit.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,PolynomialRing,load,save,lcm
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--conditions',type=int)
    ap.add_argument('--component',type=int,choices=[0,1,2,3],default=0)
    ap.add_argument('--tamper-constant',action='store_true',help='negative regression: add 1 to a0 in memory')
    args=ap.parse_args();start=time.perf_counter()
    base=['axis3','component1','component2_third','component3'][args.component]
    stem=base+'_target_integer_circuits'
    cols=load(str(OUT/(base+'_normalized_columns_colors14.sobj')))['columns']
    source=load(str(OUT/(base+'_coefficient_circuit_colors14.sobj')))
    P=PolynomialRing(ZZ,names=('U','Y'));K=P.fraction_field();U,Y=map(K,P.gens())
    def halve(f):
        scale=lcm([c.denominator() for p in [f.numerator(),f.denominator()] for c in p.coefficients()])
        def poly(p):
            if any(any(int(x)%2 for x in e) for e in p.dict()):raise ArithmeticError('odd target exponent')
            return P({tuple(int(x)//2 for x in e):ZZ(c*scale) for e,c in p.dict().items()})
        return K(poly(f.numerator()))/poly(f.denominator())
    coefficients=[[halve(f) for f in sum(c['defect_coefficients'],[])] for c in cols]
    condition_count=len(coefficients[0])
    if any(len(row)!=condition_count for row in coefficients):raise ArithmeticError('inconsistent target column dimension')
    requested=condition_count if args.conditions is None else args.conditions
    if requested<0 or requested>condition_count:ap.error('--conditions exceeds target dimension')
    a=[halve(source['nodes'][nid][1]) for nid in source['operator_nodes']]
    if args.tamper_constant:a[0]+=1
    gamma=[Y**(-2*r)*U**(-r*r)*(U*Y-1)/(U**(r+1)*Y-1) for r in range(14)]
    local_den=[lcm([f.denominator() for f in row]) for row in coefficients]
    denominators=[aa.denominator()*gg.denominator()*dd for aa,gg,dd in zip(a,gamma,local_den)]
    D=lcm(denominators)
    leaves=[];leaf_index={};leaf_stats=[]
    def leaf(p):
        p=P(p)
        if p not in leaf_index:
            leaf_index[p]=len(leaves);leaves.append(p)
            leaf_stats.append(dict(degree=[max(0,int(p.degree(x))) for x in P.gens()],
                                   l1=str(sum(abs(c) for c in p.coefficients())),monomials=len(p.dict())))
        return leaf_index[p]
    def quotient(p,d):
        q,r=p.quo_rem(d)
        if r:raise ArithmeticError('common-denominator quotient is not polynomial')
        return q
    weights=[];numerators=[]
    for r in range(14):
        weights.append([leaf(a[r].numerator()),leaf(gamma[r].numerator()),leaf(quotient(D,denominators[r]))])
        numerators.append([[leaf(coefficients[r][j].numerator()),
                            leaf(quotient(local_den[r],coefficients[r][j].denominator()))] for j in range(condition_count)])
    circuits=[];bounds=[]
    for j in range(condition_count):
        terms=[weights[r]+numerators[r][j] for r in range(14)]
        degrees=[max(sum(leaf_stats[i]['degree'][axis] for i in term) for term in terms) for axis in range(2)]
        mass=sum(product([ZZ(leaf_stats[i]['l1']) for i in term]) for term in terms)
        circuits.append(terms);bounds.append(dict(degree_box=degrees,l1_bound=str(mass),l1_bits=int(mass.nbits())))
    stride=1+max(b['degree_box'][0] for b in bounds)
    T=PolynomialRing(ZZ,'T');t=T.gen();packed_cache={}
    def packed(i):
        if i not in packed_cache:
            p=leaves[i]
            # Sage's dense ZZ polynomial backend uses FLINT. Keep all
            # variables formal by encoding monomial U^uY^y as T^(u+stride*y).
            packed_cache[i]=T({int(e[0])+stride*int(e[1]):c for e,c in p.dict().items()})
        return packed_cache[i]
    def mul_packed(ids):
        z=T(1)
        for i in ids:z*=packed(i)
        return z
    common_weights=[mul_packed(ids) for ids in weights]
    checks=[]
    for j,terms in enumerate(circuits[:requested]):
        total=T(0)
        for r,term in enumerate(terms):total+=common_weights[r]*mul_packed(numerators[r][j])
        if total:raise ArithmeticError(f'exact fixed target polynomial condition {j} is nonzero')
        checks.append(j)
        print(json.dumps(dict(phase='exact_Kronecker_zero',condition=j,
                              budget=bounds[j],seconds=time.perf_counter()-start)),flush=True)
        (OUT/(base+'_target_integer_checks_partial.json')).write_text(json.dumps(dict(conditions_exactly_checked=checks,kronecker_stride=stride,bounds=bounds,ann_all_proved=False),indent=2)+'\n')
    report=dict(knot='8_11',component=f'state component{args.component}',variables=['U=v²','Y=N²'],
      polynomial_factors=len(leaves),conditions_exactly_checked=checks,
      exact_characteristic_zero_numerator_replay=True,
      target_condition_count=condition_count,
      all_target_defect_zeros_verified=len(checks)==condition_count,
      all32_target_defect_zeros_verified=condition_count==32 and len(checks)==32,
      all64_target_defect_zeros_verified=condition_count==64 and len(checks)==64,
      all32_scalar_target_defect_zeros_verified=args.component==0 and condition_count==32 and len(checks)==32,
      maximum_degree_box=[max(b['degree_box'][i] for b in bounds) for i in range(2)],
      maximum_l1_bound_bits=max(b['l1_bits'] for b in bounds),
      kronecker_stride=stride,common_denominator_terms=len(D.dict()),
      common_denominator_degree_box=[int(D.degree(x)) for x in P.gens()],
      target_sha256=source['report']['target_sha256'],
      source_third_pole_profile_proved=False,lean_kernel_checked=False,
      full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,
      seconds=time.perf_counter()-start)
    save(dict(polynomial_ring=P,leaves=leaves,leaf_stats=leaf_stats,circuits=circuits,bounds=bounds,
      kronecker_stride=stride,common_denominator=D,original_denominators=denominators,
      local_denominators=local_den,operator_coefficients=a,color_gauge=gamma,
      source_defect_coefficients=coefficients,report=report),str(OUT/(stem+'_new.sobj')))
    (OUT/(stem+'_new.sobj')).replace(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


def product(xs):
    z=ZZ(1)
    for x in xs:z*=x
    return z


if __name__=='__main__':main()
