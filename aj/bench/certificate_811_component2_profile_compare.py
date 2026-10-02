"""Exact QQ(W,H) correspondence of source pole profiles and mapped DAG.

Compare every corrected chart's initial constant/residue coefficient with
independently normalized original source fractions. Producer evidence;
requires separate kernel source/circuit/guard and boundary integration.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,PolynomialRing,load,lcm
from certificate_811_local import OUT
from certificate_811_flint_probe import load_backend

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14)
    args=ap.parse_args();start=time.perf_counter()
    data=load(str(OUT/'component2_third_coefficient_circuit_colors14.sobj'));nodes=data['nodes']
    profile=load(str(OUT/f'component2_source_pole_profile_colors{args.colors}.sobj'))
    native=load_backend().RationalContext(2);P=PolynomialRing(QQ,names=('W','H'));H=P.fraction_field()
    def square(f):
        def pol(p):
            if any(any(int(x)%2 for x in e) for e in p.dict()):raise ArithmeticError('odd source comparison exponent')
            return P({tuple(int(x)//2 for x in e):c for e,c in p.dict().items()})
        return H(pol(f.numerator()))/pol(f.denominator())
    def number(f):
        scale=lcm([c.denominator() for p in [f.numerator(),f.denominator()] for c in p.coefficients()])
        return native.fraction({e:ZZ(c*scale) for e,c in f.numerator().dict().items()},{e:ZZ(c*scale) for e,c in f.denominator().dict().items()})
    projector=[[number(square(f)) for f in row] for row in data['initial_projector']]
    zero=number(H(0));checks=0
    def projected(row):
        nr=[number(H(f)) for f in row];out=[]
        for j in range(16):
            total=zero
            for i,f in enumerate(nr):total=total+f*projector[i][j]
            out.append(total)
        return out
    for col,source in zip(data['columns'][:args.colors],profile['columns']):
        groups=[col['initial_constant_nodes']]+[col['initial_negative_residue_nodes'][j] for j in sorted(col['initial_negative_residue_nodes'])]
        expected=[projected(source['constant'])]+[projected(source['negative_residues'][j]) for j in sorted(source['negative_residues'])]
        roots=sum(groups,[]);seen=set();todo=list(roots)
        while todo:
            i=todo.pop()
            if i in seen:continue
            seen.add(i)
            if nodes[i][0]!='rational_leaf':todo.extend(nodes[i][1:])
        needed=sorted(seen);values={};remaining={i:0 for i in needed}
        for i in needed:
            if nodes[i][0]!='rational_leaf':
                for child in nodes[i][1:]:remaining[child]+=1
        for i in roots:remaining[i]+=1
        for i in needed:
            n=nodes[i]
            if n[0]=='rational_leaf':values[i]=number(square(n[1]))
            elif n[0]=='add':values[i]=values[n[1]]+values[n[2]]
            else:values[i]=values[n[1]]*values[n[2]]
            if n[0]!='rational_leaf':
                for child in n[1:]:
                    remaining[child]-=1
                    if not remaining[child]:values.pop(child,None)
        for ids,row in zip(groups,expected):
            for i,want in zip(ids,row):
                if values[i].dictionaries()!=want.dictionaries():raise ArithmeticError('independent char0 source residue differs from mapped circuit')
                checks+=1
        print(json.dumps(dict(phase='exact_char0_source_circuit_correspondence',color=col['color'],coefficient_checks=checks,seconds=time.perf_counter()-start)),flush=True)
    report=dict(colors=args.colors,formal_parameters=['W=v²','H=N²'],independent_exact_char0_source_coefficient_equalities=checks,source_pole_profile_char0_replayed=True,source_profile_induction_kernel_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/f'component2_source_circuit_compare_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)

if __name__=='__main__':main()
