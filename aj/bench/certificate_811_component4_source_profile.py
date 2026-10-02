"""Exact original0/4 first-to-second source pole profiles over QQ(v,N).

Use the completed native four-variable source quotient, retain original
integer numerator/denominator data, then factor second-index denominators
and prove local residue equations with a strict residual-degree bound.
This is the coefficient-field version of SimplePoleProfile, without a
whole rational-sum expansion. Specializations are additional parity only.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,GF,PolynomialRing
from certificate_811_flint_probe import load_backend
from certificate_811_local import OUT

def main():
    start=time.perf_counter();d=load(str(OUT/'component4_firstaxis_native_colors14.sobj'));reference=load(str(OUT/'component4_second_coupled_fiber.sobj'));ctx=load_backend().RationalContext(3);u=(0,0,0)
    one=ctx.fraction({u:1},{u:1});zero=ctx.fraction({},{u:1});minus=ctx.fraction({u:-1},{u:1})
    def mon(e):return ctx.fraction({tuple(max(int(x),0) for x in e):1},{tuple(max(-int(x),0) for x in e):1})
    def inv(f):a,b=f.dictionaries();return ctx.fraction(b,a)
    def sub(a,b):return a+minus*b
    def div(a,b):return a*inv(b)
    Y=mon((0,0,1))
    def at(f,exps):
        a,b=f.dictionaries()
        def pol(terms):
            out={}
            for e,c in terms.items():z=(e[0]+exps[0]*e[2],e[1]+exps[1]*e[2],0);out[z]=out.get(z,0)+c
            return {e:c for e,c in out.items() if c}
        a,b=pol(a),pol(b)
        if not b:raise ZeroDivisionError('source local denominator not regular')
        mins=[min([0]+[e[i] for e in list(a)+list(b)]) for i in range(3)]
        return ctx.fraction({tuple(e[i]-mins[i] for i in range(3)):c for e,c in a.items()},{tuple(e[i]-mins[i] for i in range(3)):c for e,c in b.items()})
    def coefficient(poly,deg):return ctx.fraction({(e[0],e[1],0):c for e,c in poly.items() if e[2]==deg},{u:1})
    def equal(a,b):return not sub(a,b).dictionaries()[0]
    def from_first(pair):
        def pol(a):
            if any(e[2] for e in a):raise ArithmeticError('first source remainder still dependsX1')
            return {(e[0],e[1],e[3]):c for e,c in a.items()}
        return ctx.fraction(pol(pair[0]),pol(pair[1]))
    L=reference['connection'].base_ring();R=L.ring();K=R.base_ring();Z=K.ring().gen();F=K.base_ring();v=F(2);N=F(3);fr3=K(1)
    def spec(f):
        a,b=f.dictionaries()
        def pol(terms):return sum((F(c)*v**aa*N**bb*R.gen()**yy for (aa,bb,yy),c in terms.items()),R(0))
        return L(pol(a))/pol(b)
    fr=one;columns=[];root_checks=0;parity=0
    for rec in d['records']:
        r=rec['color']
        if r:
            fr=fr*div(sub(mon((2*r,2,0)),Y),sub(mon((2*r+2,2,0))*Y,one));fr3*=K(v**(2*r)*N**2-Z)/(v**(2*r+2)*N**2*Z-1)
        profiles=[]
        for state,pair in enumerate(rec['remainder']):
            f=from_first(pair)*fr;a,b=f.dictionaries();degree=max(e[2] for e in b);numdegree=max([e[2] for e in a],default=-1)
            if numdegree>degree:raise ArithmeticError('original second-source grows at infinity')
            const=div(coefficient(a,numdegree),coefficient(b,degree)) if numdegree==degree else zero
            residue_values={}
            for j in range(2,r+2):
                exps=(-2*j,-2,0);res=at(f*sub(Y,mon(exps)),exps)
                if res.dictionaries()[0]:residue_values[j]=res
            if len(residue_values)!=degree:raise ArithmeticError('source denominator has extra or repeated pole classes')
            Den=ctx.fraction(b,{u:1});P=ctx.fraction(a,{u:1});factor=coefficient(b,degree)
            for j in residue_values:factor=factor*sub(Y,mon((-2*j,-2,0)))
            if not equal(Den,factor):raise ArithmeticError('independent original source denominator factorization differs')
            for j,res in residue_values.items():
                exps=(-2*j,-2,0);quotient=div(Den,sub(Y,mon(exps)))
                if not equal(at(P,exps),res*at(quotient,exps)):raise ArithmeticError('source local residue numerator mismatch')
                root_checks+=1
            top=sub(P,const*Den);poly=top.dictionaries()[0]
            if degree and max([e[2] for e in poly],default=-1)>=degree:raise ArithmeticError('residual numerator degree is not strictly below root count')
            if not degree and not equal(f,const):raise ArithmeticError('root-free source constant check failed')
            if spec(f)*fr3!=reference['records'][r]['source'][state]:raise ArithmeticError('independent actual ordered source symbolic fiber parity failed')
            parity+=1;profiles.append(dict(original_source=f.dictionaries(),constant=const.dictionaries(),negative_residues={j:res.dictionaries() for j,res in residue_values.items()},denominator_degree=degree,numerator_degree=numdegree,denominator_leading_coefficient=coefficient(b,degree).dictionaries(),root_factorization_exact=True,local_residue_equations_exact=True,residual_numerator_degree_strict=True))
        columns.append(dict(color=r,profiles=profiles));report=dict(knot='8_11',original_tensor_coordinates=[0,4],formal_parameters=['v','N','X2'],source_field='QQ(v,N)(X2)',colors_completed=len(columns),exact_source_denominator_factorizations=5*len(columns),exact_local_residue_equations=root_checks,exact_structural_partial_fraction_profiles=5*len(columns),additional_independent_ordered_GF_symbolic_source_parity=parity,whole_expanded_partial_fraction_sum_replayed=False,kernel_source_profile_checked=False,fixed_Ahat_target_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
        save(dict(columns=columns,report=report),str(OUT/'component4_source_pole_profile_colors14_partial.sobj'));print(json.dumps(dict(phase='exact_actual0_4_source_pole_profile',color=r,rootchecks=root_checks,seconds=report['seconds'])),flush=True)
    save(dict(columns=columns,report=report),str(OUT/'component4_source_pole_profile_colors14.sobj'));(OUT/'component4_source_pole_profile_colors14.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
