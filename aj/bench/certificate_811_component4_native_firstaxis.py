"""Exact native four-variable original0/4 first-axis source producer.

Keep v,N,X1,X2 formal; every source rewrite is replayed exactly. The
saved independent Sage prefix is compared before adopting the backend.
The native oracle is untrusted; no kernel/source-boundary claim follows.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,ZZ,lcm
from certificate_811_flint_probe import load_backend
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14);ap.add_argument('--parity-colors',type=int,default=4);args=ap.parse_args();start=time.perf_counter()
    ctx=load_backend().RationalContext(4);unit=(0,0,0,0);one=ctx.fraction({unit:1},{unit:1});zero=ctx.fraction({},{unit:1});minus=ctx.fraction({unit:-1},{unit:1})
    def mon(e):return ctx.fraction({tuple(max(int(x),0) for x in e):1},{tuple(max(-int(x),0) for x in e):1})
    def invert(f):a,b=f.dictionaries();return ctx.fraction(b,a)
    def sub(a,b):return a+minus*b
    def div(a,b):return a*invert(b)
    def nonzero(f):return bool(f.dictionaries()[0])
    X=mon((0,0,1,0));Y=mon((0,0,0,1));x0=mon((2,2,0,0));p=mon((-4,-2,0,0));s=mon((-2,0,0,0))
    def map_terms(f,fun):
        a,b=f.dictionaries()
        def pol(terms):
            out={}
            for e,c in terms.items():
                z=fun(e);out[z]=out.get(z,0)+c
            return {e:c for e,c in out.items() if c}
        a,b=pol(a),pol(b)
        if not b:raise ZeroDivisionError('formal source substitution hits denominator')
        mins=[min([0]+[e[i] for e in list(a)+list(b)]) for i in range(4)]
        a={tuple(e[i]-mins[i] for i in range(4)):c for e,c in a.items()};b={tuple(e[i]-mins[i] for i in range(4)):c for e,c in b.items()}
        return ctx.fraction(a,b)
    def at(f,exps):return map_terms(f,lambda e:(e[0]+exps[0]*e[2],e[1]+exps[1]*e[2],0,e[3]))
    def shift(f):return map_terms(f,lambda e:(e[0]+2*e[2],e[1],e[2],e[3]))
    def color_shift(f,r):return map_terms(f,lambda e:(e[0]+r*e[1],e[1],e[2],e[3]))
    def degree(f):
        a,b=f.dictionaries();return max(e[2] for e in a)-max(e[2] for e in b) if a else -999
    def leading(f):
        a,b=f.dictionaries();an=max(e[2] for e in a);bd=max(e[2] for e in b)
        return ctx.fraction({(e[0],e[1],0,e[3]):c for e,c in a.items() if e[2]==an},{(e[0],e[1],0,e[3]):c for e,c in b.items() if e[2]==bd})
    def residue(f,exps):return at(f*sub(X,mon(exps)),exps)
    def scalar(z):return ctx.fraction({unit:int(z)},{unit:1})
    def from_coefficient(f):
        scale=lcm([c.denominator() for pol in [f.numerator(),f.denominator()] for c in pol.coefficients()])
        def pol(a):
            out={}
            for (v,n,y,z),c in a.dict().items():
                if z:raise ArithmeticError('source unexpectedlydependsX3')
                out[(int(v),int(n),0,int(y))]=int(c*scale)
            return out
        return ctx.fraction(pol(f.numerator()),pol(f.denominator()))
    def from_nested(f):
        def pol(a):
            out=zero
            for i,c in enumerate(a.list()):out=out+from_coefficient(c)*mon((0,0,i,0))
            return out
        return div(pol(f.numerator()),pol(f.denominator()))
    source=load(str(OUT/'component4_firstaxis_formal_colors4.sobj'))
    if not source['report'].get('actual_ordered_color_readout_independently_checked') or not source['report'].get('reversed_color_readout_rejected_at_2_3'):raise ArithmeticError('source-prefix reference lacks independent ordered-matrix regression')
    network=load(str(OUT/'network_flat_state.sobj'))
    rho0=from_nested(source['source_diagonal']);cross=from_nested(source['source_cross']);rho4=from_nested(source['top_diagonal'])
    if nonzero(sub(rho4,div(X*sub(X,x0),sub(X,mon((0,2,0,0)))*sub(mon((2,0,0,0))*X,one)))):raise ArithmeticError('actual native top diagonal differs')
    C=network['transports'][3];actual=C[4,4]/C[0,0]
    def original_native(f):
        scale=lcm([c.denominator() for pol in [f.numerator(),f.denominator()] for c in pol.coefficients()])
        def pol(a):
            out={}
            for (v,n,x,y,z),c in a.dict().items():
                if x%2 or y%2 or z:raise ArithmeticError('actual relative source has invalid exponent')
                out[(int(v),int(n),int(x//2),int(y//2))]=int(c*scale)
            return out
        return ctx.fraction(pol(f.numerator()),pol(f.denominator()))
    c11=original_native(actual)
    def delta(b,rho):return sub(rho*shift(b),b)
    def reduce(f,rho,highest,top=False):
        t=f;b=zero;steps=[]
        for j in range(highest,2,-1):
            beta=(-2*j,-2,0,0);res=residue(t,beta)
            if not nonzero(res):continue
            c=div(mon((2,0,0,0))*res,at(rho,beta));alpha=mon((-2*j+2,-2,0,0));piece=c*sub(invert(sub(X,alpha)),invert(sub(x0,alpha)))
            t=sub(t,delta(piece,rho));b=b+piece;steps.append(dict(kind='negative',index=j,coefficient=c.dictionaries()))
        if top:
            for j in range(highest,1,-1):
                alpha=(2*j,2,0,0);res=residue(t,alpha)
                if not nonzero(res):continue
                c=minus*res;aa=mon(alpha);piece=c*sub(invert(sub(X,aa)),invert(sub(x0,aa)))
                t=sub(t,delta(piece,rho));b=b+piece;steps.append(dict(kind='positive',index=j,coefficient=c.dictionaries()))
        while degree(t)>(1 if top else 0):
            d=degree(t);den=sub(mon((2*d-2,0,0,0)),one) if top else sub(Y*mon((2*d,0,0,0)),one)
            c=div(leading(t),den);piece=c*sub(X,x0)*mon((0,0,d-1,0));t=sub(t,delta(piece,rho));b=b+piece
            steps.append(dict(kind='infinity',degree=d,coefficient=c.dictionaries()))
        if top:
            res=residue(t,(-2,0,0,0))
            if nonzero(res):
                c=div(res,s*sub(s,x0));piece=c*sub(X,x0);t=sub(t,delta(piece,rho));b=b+piece
                steps.append(dict(kind='self',coefficient=c.dictionaries()))
        lin=leading(t) if top and degree(t)==1 else zero
        if top:t=sub(t,lin*X)
        const=leading(t) if degree(t)==0 else zero;pole=residue(t,(-4,-2,0,0));rest=const+div(pole,sub(X,p))+(lin*X if top else zero)
        if nonzero(sub(t,rest)) or nonzero(sub(f,delta(b,rho)+rest)):raise ArithmeticError('native exact original source quotient differs')
        if nonzero(at(b,(2,2,0,0))):raise ArithmeticError('native uppernormalization failed')
        return b,[const,lin,pole] if top else [const,pole],steps
    raw=one;off=zero;diagonal=one;records=[];parity=0
    for r in range(args.colors):
        if r:
            raw=raw*div(sub(mon((2*r,2,0,0)),X),sub(mon((2*r+2,2,0,0))*X,one));off=off+diagonal;diagonal=diagonal*color_shift(c11,r-1)
        src0=raw;src4=raw*off;B0,lrem,lsteps=reduce(src0,rho0,r+1)
        forced=sub(src4,cross*shift(B0));B4,urem,usteps=reduce(forced,rho4,r+1,True)
        if r<args.parity_colors:
            rec=source['records'][r]
            for actual,reference in zip([B0,B4]+lrem+urem,[from_nested(rec['lower']['flux']),from_nested(rec['upper']['flux'])]+[from_coefficient(f) for f in rec['lower']['remainder']+rec['upper']['remainder']]):
                if nonzero(sub(actual,reference)):raise ArithmeticError('independent exact Sage source-prefix parity failed')
                parity+=1
        record=dict(color=r,original_source=[src0.dictionaries(),src4.dictionaries()],lower_flux=B0.dictionaries(),upper_flux=B4.dictionaries(),remainder=[f.dictionaries() for f in lrem+urem],lower_steps=lsteps,upper_steps=usteps)
        records.append(record)
        report=dict(knot='8_11',variables=['v','N','X1','X2'],original_tensor_coordinates=[0,4],colors_completed=len(records),exact_original_coupled_native_source_replays=len(records),independent_saved_Sage_prefix_fraction_checks=parity,backend='nativeFLINT fmpz_mpoly_q',ordered_color_convention='C(N*v^(r-1))*...*C(N)',reference_reverse_order_rejected=True,fixed_Ahat_zero_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
        save(dict(records=records,report=report),str(OUT/f'component4_firstaxis_native_colors{args.colors}_partial.sobj'))
        print(json.dumps(dict(phase='exact_native_actual0_4_source_color',color=r,seconds=report['seconds'],checks=parity)),flush=True)
    save(dict(records=records,report=report),str(OUT/f'component4_firstaxis_native_colors{args.colors}.sobj'));(OUT/f'component4_firstaxis_native_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
