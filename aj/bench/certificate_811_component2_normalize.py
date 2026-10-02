"""Normalize individual coupled second-axis columns over QQ(v,N,X3).

Use native exact fractions in W=v²,H=N²,X3, with saved independent Sage
parity checks available. Keep original target weights outside columns.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,GF,PolynomialRing,load,save,lcm
from certificate_811_local import OUT
from certificate_811_flint_probe import load_backend

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14)
    ap.add_argument('--source-colors',type=int,default=14);ap.add_argument('--component',type=int,choices=[2,4],default=2);ap.add_argument('--resume',action='store_true')
    ap.add_argument('--sage-parity-colors',type=int,default=0)
    args=ap.parse_args();start=time.perf_counter()
    base=f'component{args.component}_second'
    filename=OUT/f'{base}_coefficient_circuit_colors{args.source_colors}_compact.sobj'
    if not filename.exists():filename=OUT/f'{base}_coefficient_circuit_colors{args.source_colors}.sobj'
    data=load(str(filename));nodes=data['nodes'];K=data['field']
    HP=PolynomialRing(QQ,names=('W','H','X3'));H=HP.fraction_field();native=load_backend().RationalContext(3)
    def halve(f):
        def poly(p):
            if any(int(e[0])%2 or int(e[1])%2 for e in p.dict()):raise ArithmeticError('coefficient outside QQ(v²,N²,X3)')
            return HP({(int(e[0])//2,int(e[1])//2,int(e[2])):c for e,c in p.dict().items()})
        return H(poly(f.numerator()))/poly(f.denominator())
    def restore(f):
        def poly(p):return K.ring()({(2*int(e[0]),2*int(e[1]),int(e[2])):c for e,c in p.dict().items()})
        return K(poly(f.numerator()))/poly(f.denominator())
    def to_native(f):
        scale=lcm([c.denominator() for p in [f.numerator(),f.denominator()] for c in p.coefficients()])
        return native.fraction({e:ZZ(c*scale) for e,c in f.numerator().dict().items()},{e:ZZ(c*scale) for e,c in f.denominator().dict().items()})
    def from_native(f):
        a,b=f.dictionaries();return H(HP(a))/HP(b)
    columns=[];parity=0;checkpoint=OUT/f'{base}_normalized_columns_colors{args.colors}_partial.sobj'
    if args.resume:
        prior=load(str(checkpoint));columns=prior['columns'];parity=prior['report'].get('exact_sage_cross_checks',0)
    for col in data['columns'][len(columns):args.colors]:
        roots=col['remainder_nodes'];seen=set();todo=list(roots)
        while todo:
            i=todo.pop()
            if i in seen:continue
            seen.add(i)
            if nodes[i][0]!='rational_leaf':todo.extend(nodes[i][1:])
        needed=sorted(seen);values={};sagevalues={};remaining={i:0 for i in needed}
        for i in needed:
            if nodes[i][0]!='rational_leaf':
                for child in nodes[i][1:]:remaining[child]+=1
        for i in roots:remaining[i]+=1
        print(json.dumps(dict(phase='normalize_start',color=col['color'],nodes=len(needed),seconds=time.perf_counter()-start)),flush=True)
        for count,i in enumerate(needed):
            node=nodes[i]
            if node[0]=='rational_leaf':
                f=halve(node[1]);values[i]=to_native(f)
                if col['color']<args.sage_parity_colors:sagevalues[i]=f
            elif node[0]=='add':
                values[i]=values[node[1]]+values[node[2]]
                if col['color']<args.sage_parity_colors:sagevalues[i]=sagevalues[node[1]]+sagevalues[node[2]]
            else:
                values[i]=values[node[1]]*values[node[2]]
                if col['color']<args.sage_parity_colors:sagevalues[i]=sagevalues[node[1]]*sagevalues[node[2]]
            if node[0]!='rational_leaf':
                for child in node[1:]:
                    remaining[child]-=1
                    if not remaining[child]:values.pop(child,None);sagevalues.pop(child,None)
            if count and count%1000==0:print(json.dumps(dict(phase='normalize_progress',color=col['color'],nodes=count,total=len(needed),seconds=time.perf_counter()-start)),flush=True)
        coeffs=[]
        for i in roots:
            value=from_native(values[i]);coeffs.append(restore(value))
            if col['color']<args.sage_parity_colors:
                if value!=sagevalues[i]:raise ArithmeticError('independent Sage fraction parity failed')
                parity+=1
        columns.append(dict(color=col['color'],remainder_coefficients=coeffs))
        report=dict(colors_completed=len(columns),exact_sage_cross_checks=parity,formal_parameters=['v','N','X3'],backend='native FLINT fmpz_mpoly_q',coefficient_circuit_exactly_evaluated=True,fixed_Ahat_zero_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
        save(dict(field=K,columns=columns,report=report),str(checkpoint))
        print(json.dumps(dict(phase='normalized',color=col['color'],term_counts=[len(f.numerator().dict())+len(f.denominator().dict()) for f in coeffs],**report)),flush=True)
    save(dict(field=K,columns=columns,report=report),str(OUT/f'{base}_normalized_columns_colors{args.colors}.sobj'))
    (OUT/f'{base}_normalized_columns_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
