"""Find a geometric inverse-Habiro certificate for R*stored H_5_1.

Use the complete independent symbolic fusion inputs. Both t and s remain
indeterminate. The unknowns are the left multiplier and an odd Laurent
Green current. Initial-state embeddings are not required by this route.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,LaurentPolynomialRing,matrix,vector,lcm
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def reciprocal(c,Z):
    """Descend a symmetric Laurent polynomial; reject asymmetric inputs."""
    z=Z.gen();terms=c.dict()
    if any(terms.get(-i,0)!=a for i,a in terms.items()):
        raise ValueError('Green column is not reciprocal')
    out=Z(terms.get(0,0));a,b=Z(2),z
    for i in range(1,max(map(abs,terms),default=0)+1):
        out+=terms.get(i,0)*b;a,b=b,z*b-a
    w=c.parent().gen()+c.parent().gen()**-1
    assert sum((c.parent()(a)*w**i for i,a in out.dict().items()),c.parent()(0))==c
    return out


def run(path,max_left_order=8,max_degree=14):
    store=Store(DEFAULT_DB);data=json.loads(Path(path).read_text())
    sources={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
             for name in ('cinquefoil_H_green.py','skein_store.py')}
    sources['multitelescoping.py']=hashlib.sha256((ROOT/'aj/multitelescoping.py').read_bytes()).hexdigest()
    design={'schema':'cinquefoil-fixed-H-symbolic-Green-v1','input_sha256':digest(data),
            'sources':sources,'max_left_order':max_left_order,'max_degree':max_degree}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    print('TASK',task,flush=True)
    B=PolynomialRing(QQ,names=('t','s'));t,s=map(B.fraction_field(),B.gens());K=t.parent()
    q=t**-4;v=t**-2
    Z=PolynomialRing(K,'z');z=Z.gen()
    U=matrix(Z,data['U_polynomial_in_z']);rank=U.nrows()
    stored=data['design']['stored_H'];h=stored['order']
    H=[sum(K(c)*q**e*s**j for b,j,e,c in stored['coefficients'] if b==i) for i in range(h+1)]
    L=LaurentPolynomialRing(K,'u');u=L.gen();zz=u+1/u
    sys.path.insert(0,str(ROOT/'aj'))
    from multitelescoping import fraction_free_kernel
    def shift(c,j):return K(c)(s=q**j*s)
    def ore_product(a,b):
        out=[K(0)]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):out[i+j]+=c*shift(d,i)
        return out
    # Odd Laurent polynomial / (u-u^-1) is symmetric Laurent polynomial.
    def divided_odd(c):
        terms=c.dict()
        if any(terms.get(-i,0)!=-a for i,a in terms.items()):
            raise ValueError('non-odd Green column')
        out=Z(0);previous,current=Z(0),Z(1)
        for i in range(1,max(map(abs,terms),default=0)+1):
            out+=terms.get(i,0)*current
            previous,current=current,z*current-previous
        reconstructed=sum((L(a)*zz**i for i,a in out.dict().items()),L(0))
        assert (u-u**-1)*reconstructed==c
        return out
    def embed(poly,ring):
        w=ring(u)+ring(u)**-1
        return sum((ring(c)*w**i for i,c in poly.dict().items()),ring(0))
    for ell in range(max_left_order+1):
        d=h+ell;a=q**(d+1)*s;edge=z-a-1/a
        relative=[]
        for i in range(d+1):
            p=Z(1)
            for j in range(i+1,d+1):p*=z-q**(j+1)*s-q**(-j-1)/s
            relative.append(p)
        targets=[sum(shift(H[b],j)*relative[j+b] for b in range(h+1)) for j in range(ell+1)]
        columns=[];specs=[]
        for degree in range(1,max_degree+1):
            power=degree-1
            # Cancel the moving kernel denominators BEFORE linear algebra.
            # kp*Z(q*u) and km*Z(u/q) are these Laurent polynomials.
            plus=L(-v/(a*q))*(u-a)*(q*u-a)*u**-1
            minus=L(v/q)*(1-a*u)*(u-q/a)*u**-1
            diag=plus*(q*u-q**-1*u**-1)*(q*u+q**-1*u**-1)**power
            diag+=minus*(q**-1*u-q*u**-1)*(q**-1*u+q*u**-1)**power
            diagonal=divided_odd(diag)
            for j in range(rank):
                col=-edge*z**power*U.column(j);col[j]+=diagonal
                columns.append(col);specs.append((j,power))
            all_columns=columns+[-vector(Z,[target]+[Z(0)]*(rank-1)) for target in targets[:-1]]
            rhs=vector(Z,[targets[-1]]+[Z(0)]*(rank-1))
            height=1+max(c.degree() for col in all_columns+[rhs] for c in col)
            A=matrix(K,[[col[j][k] for col in all_columns] for j in range(rank) for k in range(height)])
            bvec=vector(K,[rhs[j][k] for j in range(rank) for k in range(height)])
            # A nonzero (n+1)-minor after a DEFINED reduction certifies that
            # no solution exists over QQ(t,s). Images never certify existence.
            excluded=False
            for tv,sv in ((2,3),(3,2)):
                F=GF(1000003)
                def ev(c):return F(c.numerator()(tv,sv))/F(c.denominator()(tv,sv))
                try:aug=A.augment(matrix(K,len(bvec),1,list(bvec))).apply_map(ev)
                except ZeroDivisionError:continue
                if aug.rank()>A.ncols():excluded=True;break
            if excluded:
                store.put(task,'excluded',f'{ell}:{degree}',{'left_order':ell,'current_degree':degree,
                           'defined_augmented_minor_exclusion':True});continue
            print('EXACT SOLVE left order',ell,'current degree',degree,'shape',A.dimensions(),flush=True)
            candidates=fraction_free_kernel(A.augment(matrix(K,len(bvec),1,list(bvec))))
            answer=next((-row[:-1]/row[-1] for row in candidates if row[-1]),None)
            if answer is None:
                store.put(task,'excluded',f'{ell}:{degree}',{'left_order':ell,'current_degree':degree,
                           'exact_kernel_exclusion':True});continue
            assert A*answer==bvec
            multiplier=list(answer[len(specs):])+[K(1)]
            current=vector(Z,rank)
            for c,(j,k) in zip(answer,specs):current[j]+=c*z**k
            P=ore_product(multiplier,H)
            # Clear every t,s denominator, including the witness.
            common=lcm([c.denominator() for c in multiplier+P]+[c.denominator() for p in current for c in p])
            multiplier=[K(common*c) for c in multiplier];P=[K(common*c) for c in P];current*=common
            assert ore_product(multiplier,H)==P
            assert all(c.denominator()==1 for c in multiplier+P)
            assert all(c.denominator()==1 for p in current for c in p)
            S=vector(L,[embed(edge,L)*(u-u**-1)*embed(p,L) for p in current])
            LF=L.fraction_field();uu=LF.gen()
            def ushift(c,j):
                c=LF(c);return c.numerator()(q**j*uu)/c.denominator()(q**j*uu)
            kp=LF(v*(uu-a)/(1-q*a*uu));km=LF(v*(1-a*uu)/(uu-q*a))
            UL=matrix(LF,[[embed(p,LF) for p in row] for row in U.rows()])
            actual=kp*vector(LF,[ushift(c,1) for c in S])+km*vector(LF,[ushift(c,-1) for c in S])-UL*vector(LF,S)
            target=LF(uu-1/uu)*sum(P[i]*embed(relative[i],LF) for i in range(d+1))
            assert actual==vector(LF,[target]+[LF(0)]*(rank-1))
            for c in S:
                assert LF(c)(u=a)==0 and LF(c)(u=1/a)==0
                assert ushift(c,0)(u=1/uu)==-LF(c)
            assert target+LF(uu-1/uu)*embed(relative[0],LF)!=actual[0]
            result={'task':task,'design':design,'stored_H':stored,'left_multiplier_order':ell,
                    'operator_order':d,'current_degree':degree,'coefficient_field':'QQ(t,s)',
                    'q':'t^-4','v':'t^-2','left_multiplier':list(map(str,multiplier)),
                    'operator':list(map(str,P)),'current_reciprocal_polynomials':list(map(str,current)),
                    'input_trace':data,'exact_Ore_product_R_H':True,'exact_Green_identity':True,
                    'moving_support_edges_zero':True,'all_coefficient_denominators_cleared':True,
                    'current_u_denominators_monomial':True,'corrupt_operator_rejected':True,
                    'R_H_empty_zero_inverse_Habiro':True,'H_empty_zero_claimed':ell==0,
                    'geometric_binding':'independent colored fusion and independent slide rows in input_trace',
                    'support_argument':'G(k,N)=g(k+d,N) S(k,N)/(v-v^-1). At N=+/- (k+d+1), S=0. On the common interior use the exact kernel ratios; outside, the finite-support kernel and both shifted currents vanish. Pair with odd unreduced skein evaluations satisfying the U trace equation.',
                    'minimality_claimed':False,'lean_certified':False}
            store.put(task,'result',0,result)
            print('SAVED',immutable_export('cinquefoil_H_Green',result),flush=True);return result
        print('BOUNDED left order exhausted',ell,flush=True)
    return None


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('path');p.add_argument('--max-left-order',type=int,default=8)
    p.add_argument('--max-degree',type=int,default=14);args=p.parse_args()
    run(args.path,args.max_left_order,args.max_degree)
