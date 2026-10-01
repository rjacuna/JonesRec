"""Extract the interior proper-hypergeometric term from a generated knot sum.

The domain and guards are retained. Ratios apply on admissible lattice points
where shifted supports overlap; they are NOT boundary certificates.
"""
from collections import Counter
from functools import lru_cache
from knot_sum import Expr,Compiler,expr,serialize
from sage.all import QQ,PolynomialRing,ZZ


def flatten(root):
    domains=[];guards=[];factors=[]
    def walk(e,power=1):
        op,a=e.op,e.args
        if op=='sum':
            if power!=1: raise ValueError('inverse of a sum is not hypergeometric')
            domains.append((a[0],a[1:4]));walk(a[4]);return
        if op=='guard':
            if power!=1: raise ValueError('inverse guard')
            guards.append(a[0]);walk(a[1]);return
        if op=='mul': walk(a[0],power);walk(a[1],power);return
        if op=='div': walk(a[0],power);walk(a[1],-power);return
        if e==expr(1): return
        factors.append((e,power))
    walk(root)
    return domains,guards,factors


class Term:
    def __init__(self,root):
        self.root=root
        self.domains,self.guards,factors=flatten(root)
        self.names=['n']+[name for name,_ in self.domains]
        if len(set(self.names))!=len(self.names): raise ValueError('duplicate binder')
        self.indices=PolynomialRing(QQ,names=self.names)
        self.iv=dict(zip(self.names,self.indices.gens()))
        self.monomials=PolynomialRing(QQ,names=['A']+['X'+n for n in self.names])
        self.field=self.monomials.fraction_field()
        self.A=self.field(self.monomials.gen(0))
        self.xv=dict(zip(self.names,map(self.field,self.monomials.gens()[1:])))
        self.integrality=[];self.factorials=Counter();self.exponent=self.indices(0);self.sign=self.indices(0)
        self.d_exponent=self.indices(0)
        for e,power in factors:
            op,a=e.op,e.args
            if op=='qfac': self.factorials[self.index(a[0])]+=power
            elif op=='qint':
                ix=self.index(a[0]);self.factorials[ix]+=power;self.factorials[ix-1]-=power
            elif op=='Apow': self.exponent+=power*self.index(a[0])
            elif op=='dPow': self.d_exponent+=power*self.index(a[0])
            elif op=='sign': self.sign+=power*self.index(a[0])
            elif op=='int' and a[0] in (1,-1): self.sign+=power*(a[0]==-1)
            else: raise ValueError(f'unsupported scalar atom {op}')
        self.factorials={p:e for p,e in self.factorials.items() if e}
    def index(self,e):
        op,a=e.op,e.args
        if op=='int': return self.indices(a[0])
        if op=='var': return self.iv[a[0]]
        if op=='add': return self.index(a[0])+self.index(a[1])
        if op=='sub': return self.index(a[0])-self.index(a[1])
        if op=='mul': return self.index(a[0])*self.index(a[1])
        if op=='floor':
            den=self.index(a[1])
            if not den.is_constant() or not den: raise ValueError('nonconstant index divisor')
            raw=self.index(a[0])/QQ(den)
            raw=self.indices(raw)
            # This substitution is legitimate only when raw is integral.
            self.integrality.append(raw)
            return raw
        raise ValueError(f'index is not polynomial: {op}')
    def unit_lattice(self):
        """Scale step-two channel labels; retain all support constraints.

        This removes half-integral factorial indices in standard 4-plats.
        More general parity patterns are rejected, not silently discarded.
        """
        from copy import copy
        scales={'n':1}
        for name,(lo,hi,step) in self.domains:
            if step.op!='int' or step.args[0] not in (1,2):
                raise ValueError('unsupported lattice step')
            scale=step.args[0]
            if scale==2:
                if lo.op=='abs': base=self.index(lo.args[0])
                else: base=self.index(lo)
                if base!=0: raise ValueError('nonzero residue requires a parity split')
            scales[name]=scale
        def scaled(p):
            return self.indices(p(*[scales[name]*self.iv[name] for name in self.names]))
        out=copy(self)
        out.factorials={scaled(p):e for p,e in self.factorials.items()}
        out.exponent=scaled(self.exponent);out.sign=scaled(self.sign)
        out.d_exponent=scaled(self.d_exponent)
        out.integrality=[scaled(p) for p in self.integrality]
        if any(c.denominator()!=1 for p in out.integrality for c in p.coefficients()):
            raise ValueError('unresolved parity class')
        out.scales=scales
        return out

    def active_part(self,summation):
        """Remove factors independent of the eliminated labels (a gauge).

        This is an interior algebra optimization only. Restore the gauge in
        the telescoper coefficients and check against the original problem;
        the returned object is not the original finite-sum source.
        """
        from copy import copy
        chosen={self.iv[n] for n in summation}
        def active(p): return bool(chosen.intersection(p.variables()))
        def part(p):
            return self.indices(sum(c*m for c,m in zip(p.coefficients(),p.monomials()) if active(m)))
        out=copy(self)
        out.factorials={p:e for p,e in self.factorials.items() if active(p)}
        out.exponent=part(self.exponent);out.sign=part(self.sign)
        out.d_exponent=part(self.d_exponent)
        return out
    @lru_cache(None)
    def shift(self,p,name,step=2):
        return self.indices(p.subs({self.iv[name]:self.iv[name]+step}))
    def exponential(self,p):
        p=self.indices(p)
        if p.total_degree()>1: raise ValueError('nonlinear shift exponent')
        if any(c.denominator()!=1 for c in p.coefficients()):
            raise ValueError('fractional monomial power requires a parity split')
        result=self.A**ZZ(p.constant_coefficient())
        for name in self.names:
            result*=self.xv[name]**ZZ(p.monomial_coefficient(self.iv[name]))
        return result
    def quantum_integer(self,p):
        u=self.exponential(2*p)
        return (u-u**(-1))/(self.A**2-self.A**(-2))
    @lru_cache(None)
    def ratio_factors(self,name,step=2):
        """Factored rational ratio t(v+step)/t(v), avoiding expansion."""
        ds=self.shift(self.sign,name,step)-self.sign
        if not ds.is_constant() or QQ(ds).denominator()!=1:
            raise ValueError('nonconstant sign ratio requires a parity split')
        scalar=(-1 if int(ds)%2 else 1)*self.exponential(self.shift(self.exponent,name,step)-self.exponent)
        dd=self.shift(self.d_exponent,name,step)-self.d_exponent
        if not dd.is_constant() or QQ(dd).denominator()!=1:
            raise ValueError('nonconstant quantum-scale shift')
        scalar*=(self.A**2-self.A**(-2))**int(dd)
        parts=Counter()
        for p,e in self.factorials.items():
            d=self.shift(p,name,step)-p
            if not d.is_constant() or QQ(d).denominator()!=1:
                raise ValueError('nonintegral factorial shift')
            d=int(d)
            for j in range(1,d+1): parts[p+j]+=e
            for j in range(d+1,1): parts[p+j]-=e
        return scalar,{p:e for p,e in parts.items() if e}
    def ratio(self,name,step=2):
        scalar,parts=self.ratio_factors(name,step)
        for p,e in parts.items(): scalar*=self.quantum_integer(p)**e
        return scalar
    def scalar_value(self,env,A):
        """Evaluate the flattened scalar on an admissible integer point."""
        def ix(p):
            value=p(*[env[n] for n in self.names])
            if value.denominator()!=1: raise ValueError('point violates integral lattice')
            return int(value)
        for p in self.integrality: ix(p)
        result=(-1 if ix(self.sign)%2 else 1)*A**ix(self.exponent)
        result*=(A**2-A**(-2))**ix(self.d_exponent)
        for p,e in self.factorials.items():
            k=ix(p)
            if k<0: raise ValueError('point outside factorial support')
            fac=A**0
            for j in range(1,k+1): fac*=(A**(2*j)-A**(-2*j))/(A**2-A**(-2))
            result*=fac**e
        return result
    def compatible(self,left,right,step=2):
        """Check commuting shifts in factored form, without polynomial expansion."""
        sa,fa=self.ratio_factors(left,step)
        sb,fb=self.ratio_factors(right,step)
        def moved_scalar(s,name):
            gens=list(self.monomials.gens())
            substitution=list(map(self.field,gens))
            i=self.names.index(name)+1
            substitution[i]*=self.A**step
            return self.field(s.numerator()(*substitution))/self.field(s.denominator()(*substitution))
        difference=Counter(fa)
        for p,e in fb.items(): difference[self.shift(p,left,step)]+=e
        for p,e in fb.items(): difference[p]-=e
        for p,e in fa.items(): difference[self.shift(p,right,step)]-=e
        return (not any(difference.values()) and
                sa*moved_scalar(sb,left)==sb*moved_scalar(sa,right))
    def evaluate_ratio(self,name,env,A,step=2):
        scalar,parts=self.ratio_factors(name,step)
        values=[A]+[A**env[v] for v in self.names]
        result=scalar.numerator()(*values)/scalar.denominator()(*values)
        for p,e in parts.items():
            k=p(*[env[v] for v in self.names])
            if k.denominator()!=1: raise ValueError('point outside integral lattice')
            k=int(k)
            result*=((A**(2*k)-A**(-2*k))/(A**2-A**(-2)))**e
        return result
    def report(self,step=2):
        counts={}
        for name in self.names:
            scalar,parts=self.ratio_factors(name,step)
            counts[name]={'quantum_integer_factors':len(parts),'scalar':str(scalar)}
        return dict(variables=self.names,shift_step=step,factorials=len(self.factorials),
            guard_count=len(self.guards),integrality_obligations=len(set(self.integrality)),
            shift_ratios=counts,boundaries_certified=False)


def main():
    import argparse,json
    from pathlib import Path
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--word',required=True)
    ap.add_argument('--strands',type=int,required=True)
    ap.add_argument('--closure',choices=['plat','markov'],default='plat')
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    root=Compiler().compile([int(x) for x in args.word.split(',')],args.strands,args.closure)
    t=Term(root).unit_lattice()
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(t.report(step=1),indent=2)+'\n')
    print('Extracted',len(t.names),'interior shift ratios from the presentation.')

if __name__=='__main__': main()
