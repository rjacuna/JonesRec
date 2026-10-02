"""Export a rational identity in any finite set of variables to Lean.

Only algebra is certified. Sequence interpretations, supports and endpoint
obligations remain separate. No knot names or q-hypergeometric assumptions.
"""
import re
from sage.all import QQ, PolynomialRing, prod, gcd


def flatten_terms(terms):
    """Flatten QQ(parameters)(summation variables) without specialization.

    Parameter and summation counts are unrestricted. Repeated variable names
    are refused rather than silently identified. Only characteristic-zero
    rational coefficients are supported by this Lean exporter.
    """
    if not terms:
        raise ValueError('nonempty terms required')
    L=terms[0].parent();R=L.ring();K=R.base_ring()
    if K == QQ:
        return list(map(L,terms))
    B=K.ring()
    if B.base_ring() != QQ:
        raise ValueError('expected rational functions over QQ(parameters)')
    names=list(B.variable_names())+list(R.variable_names())
    if len(names) != len(set(names)):
        raise ValueError('parameter and summation variable names overlap')
    S=PolynomialRing(QQ,names=names);T=S.fraction_field()
    params=list(map(T,S.gens()[:B.ngens()]))
    variables=list(map(T,S.gens()[B.ngens():]))
    def coefficient(c):
        c=K(c)
        return T(c.numerator()(*params))/T(c.denominator()(*params))
    def polynomial(p):
        out=T(0)
        for es,c in p.dict().items():
            if R.ngens()==1 and not hasattr(es,'__iter__'): es=(int(es),)
            out+=coefficient(c)*prod(x**e for x,e in zip(variables,es))
        return out
    result=[polynomial(L(t).numerator())/polynomial(L(t).denominator()) for t in terms]
    if sum(terms)==0 and sum(result)!=0:
        raise ArithmeticError('flattening changed the identity')
    return result


def lean_identity(terms,namespace='RationalIdentity',factor_content=False):
    if not terms or not re.fullmatch('[A-Za-z][A-Za-z0-9_]*',namespace):
        raise ValueError('nonempty identity and a valid namespace required')
    L=terms[0].parent();S=L.ring();terms=list(map(L,terms))
    if sum(terms)!=0: raise ValueError('rational identity is false')
    variables=[f'x{i}' for i in range(S.ngens())]
    args=' '.join(variables)
    def balanced_sum(chunks):
        if not chunks: return '(0 : K)'
        if len(chunks) == 1: return chunks[0]
        mid = len(chunks)//2
        return '('+balanced_sum(chunks[:mid])+' + '+balanced_sum(chunks[mid:])+')'
    def poly(p):
        chunks=[]
        for es,c in sorted(S(p).dict().items()):
            if S.ngens() == 1 and not hasattr(es, '__iter__'):
                es = (int(es),)
            elif not isinstance(es,tuple):
                es=tuple(es)
            scalar=f'({c.numerator()} : K)'
            if c.denominator()!=1: scalar=f'({scalar} / {c.denominator()})'
            factors=[scalar]+[x if e==1 else f'{x}^{e}' for x,e in zip(variables,es) if e]
            chunks.append(' * '.join(factors))
        return '('+balanced_sum(chunks)+')'
    factorizations=[t.denominator().factor() for t in terms]
    factors=[];powers=[]
    for fs in factorizations:
        for f,e in fs:
            if f not in factors: factors.append(f);powers.append(int(e))
            else: powers[factors.index(f)]=max(powers[factors.index(f)],int(e))
    def factored(unit,es):
        chunks=[f'(({unit.numerator()} : K) / {unit.denominator()})']
        chunks += [f'(f{i} {args}) ^ {e}' for i,e in enumerate(es) if e]
        return ' * '.join(chunks)
    common= S.prod(f**e for f,e in zip(factors,powers))
    definitions=[]
    canonical={f:f'f{i}' for i,f in enumerate(factors)}
    for i,f in enumerate(factors):
        definitions.append(f'def f{i} ({args} : K) : K := {poly(f)}')
    numerator_factors=[]
    for i,t in enumerate(terms):
        fs=factorizations[i];es=[0]*len(factors)
        for f,e in fs: es[factors.index(f)]=int(e)
        missing=[a-b for a,b in zip(powers,es)]
        # Factoring keeps the emitted term small; the final kernel identity
        # still unfolds and checks every polynomial factor.
        nfs=t.numerator().factor() if t else []
        unit=nfs.unit() if t else QQ(0)
        nchunks=[f'(({unit.numerator()} : K) / {unit.denominator()})']
        for j,(f,e) in enumerate(nfs):
            if factor_content and f in canonical:
                name=canonical[f]
            else:
                name=f'nf{i}_{j}'
                numerator_factors.append(name)
                definitions.append(f'def {name} ({args} : K) : K := {poly(f)}')
                canonical[f]=name
            nchunks.append(f'({name} {args}) ^ {e}')
        definitions.append(f'def n{i} ({args} : K) : K := '+' * '.join(nchunks))
        definitions.append(f'def d{i} ({args} : K) : K := {factored(fs.unit(),es)}')
        definitions.append(f'def m{i} ({args} : K) : K := {factored(1/fs.unit(),missing)}')
        definitions.append(f'def c{i} ({args} : K) : K := n{i} {args} * m{i} {args}')
    definitions.append(f'def common ({args} : K) : K := {factored(S.base_ring()(1),powers)}')
    if factor_content:
        cleared=[S(t*common) for t in terms]
        content=gcd(cleared)
        if not content:content=S(1)
        representatives={};associates=[]
        for f,name in canonical.items():
            lead=f.leading_coefficient();monic=S(f/lead)
            if monic in representatives:
                previous,previous_lead=representatives[monic]
                associates.append((name,previous,lead/previous_lead))
            else:
                representatives[monic]=(name,lead)
        def content_expression(p):
            if not p:return '((0 : K) / 1)'
            fs=p.factor();unit=fs.unit()
            chunks=[]
            for f,e in fs:
                if f not in canonical:
                    monic=S(f/f.leading_coefficient())
                    if monic not in representatives:
                        raise ArithmeticError('content factor missing from original factorization')
                    name,lead=representatives[monic]
                    unit*=(f.leading_coefficient()/lead)**e
                else:name=canonical[f]
                chunks.append(f'({name} {args}) ^ {e}')
            return ' * '.join([f'(({unit.numerator()} : K) / {unit.denominator()})']+chunks)
        definitions.append(f'def shared ({args} : K) : K := {content_expression(content)}')
        for i,c in enumerate(cleared):
            reduced=S(c/content)
            assert content*reduced==c
            definitions.append(f'def r{i} ({args} : K) : K := {content_expression(reduced)}')
    equations=[]
    for i in range(len(terms)):
        equations.append(f'''  have dm{i} : d{i} {args} * m{i} {args} = common {args} := by
    unfold d{i} m{i} common
    ring
  have e{i} : n{i} {args} / d{i} {args} = c{i} {args} / common {args} := by
    apply (div_eq_div_iff h{i} hc).2
    rw [← dm{i}]
    unfold c{i}
    ring''')
    expr=' + '.join(f'n{i} {args} / d{i} {args}' for i in range(len(terms)))
    num=' + '.join(f'c{i} {args}' for i in range(len(terms)))
    hyp='\n'.join(f'    (h{i} : d{i} {args} ≠ 0)' for i in range(len(terms)))
    proof='\n'.join(equations)
    proof+='\n  rw ['+', '.join(f'e{i}' for i in range(len(terms)))+']'
    proof+='\n  simp only [← add_div]'
    unfold=[name for i in range(len(terms)) for name in (f'c{i}',f'n{i}',f'm{i}')]
    unfold += [f'f{i}' for i in range(len(factors))]
    unfold += numerator_factors
    if factor_content:
        for i,(name,previous,ratio) in enumerate(associates):
            scalar=f'(({ratio.numerator()} : K) / {ratio.denominator()})'
            proof+=f'\n  have assoc{i} : {name} {args} = {scalar} * {previous} {args} := by\n'
            proof+=f'    unfold {name} {previous}\n    ring'
        for i in range(len(terms)):
            proof+=f'\n  have cf{i} : c{i} {args} = shared {args} * r{i} {args} := by\n'
            proof+=f'    unfold c{i} n{i} m{i} shared r{i}\n'
            if associates:proof+='    try simp only ['+', '.join(f'assoc{j}' for j in range(len(associates)))+']\n'
            proof+='    ring'
        reduced_num=' + '.join(f'r{i} {args}' for i in range(len(terms)))
        reduced_unfold=[f'r{i}' for i in range(len(terms))]+list(dict.fromkeys(canonical.values()))
        proof+=f'\n  have reduced_zero : {reduced_num} = (0 : K) := by\n    simp only ['+', '.join(reduced_unfold)+']\n    ring'
        proof+=f'\n  have hz : {num} = (0 : K) := by\n    rw ['+', '.join(f'cf{i}' for i in range(len(terms)))+']'
        proof+=f'\n    linear_combination shared {args} * reduced_zero'
    else:
        proof+=f'\n  have hz : {num} = (0 : K) := by\n    simp only ['+', '.join(unfold)+']\n    ring'
    proof+='\n  rw [hz, zero_div]'
    return f'''import Mathlib
namespace {namespace}
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable {{K : Type*}} [Field K] [CharZero K]
-- Variable order: {', '.join(S.variable_names())}
{chr(10).join(definitions)}
theorem algebra ({args} : K)
{hyp}
    (hc : common {args} ≠ 0) : {expr} = 0 := by
{proof}
#print axioms algebra
end
end {namespace}
'''
