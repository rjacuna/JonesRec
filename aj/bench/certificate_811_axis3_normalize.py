"""Normalize individual third-axis defect columns over QQ(v,N).

This retains target linearity and saves every completed column. It does
not normalize the huge fixed target, and does not establish AnnAll.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14)
    ap.add_argument('--resume',action='store_true')
    ap.add_argument('--square-parameters',action='store_true')
    ap.add_argument('--component',type=int,choices=[0,1,2,3,4],default=0)
    ap.add_argument('--flint',action='store_true',help='use independently cross-checked native FLINT multivariate fractions')
    ap.add_argument('--sage-parity-colors',type=int,default=0,help='independently replay the requested early columns using Sage fractions')
    args=ap.parse_args();start=time.perf_counter()
    if args.flint and not args.square_parameters:ap.error('--flint requires --square-parameters')
    base=['axis3','component1','component2_third','component3','component4'][args.component]
    prefix=base+'_normalized_columns'
    data=load(str(OUT/(base+'_coefficient_circuit_colors14.sobj')));nodes=data['nodes'];K=data['field']
    HP=PolynomialRing(QQ,names=('v2','N2'));H=HP.fraction_field()
    if args.flint:
        from certificate_811_flint_probe import load_backend
        from sage.all import ZZ,lcm
        native=load_backend().RationalContext(2)
        def to_native(f):
            scale=lcm([c.denominator() for p in [f.numerator(),f.denominator()] for c in p.coefficients()])
            return native.fraction({e:ZZ(c*scale) for e,c in f.numerator().dict().items()},
                                   {e:ZZ(c*scale) for e,c in f.denominator().dict().items()})
        def from_native(f):
            a,b=f.dictionaries();return H(HP(a))/HP(b)
    def halve(f):
        def poly(p):
            if any(any(int(x)%2 for x in e) for e in p.dict()):
                raise ArithmeticError('coefficient leaf is outside QQ(v²,N²)')
            return HP({tuple(int(x)//2 for x in e):c for e,c in p.dict().items()})
        return H(poly(f.numerator()))/poly(f.denominator())
    def restore(f):
        def poly(p):return K.ring()({tuple(2*int(x) for x in e):c for e,c in p.dict().items()})
        return K(poly(f.numerator()))/poly(f.denominator())
    values={};columns=[];parity_checks=0
    if args.resume:
        checkpoint=OUT/f'{prefix}_colors{args.colors}_partial.sobj'
        if not checkpoint.exists() and args.component==0:checkpoint=OUT/'axis3_normalized_columns_partial.sobj'
        columns=load(str(checkpoint))['columns']
    def required(roots):
        todo=list(roots);seen=set()
        while todo:
            i=todo.pop()
            if i in values or i in seen:continue
            seen.add(i);node=nodes[i]
            if node[0]!='rational_leaf':todo.extend(node[1:])
        return sorted(seen)
    for col in data['columns'][len(columns):args.colors]:
        roots=sum(col['defect_nodes'],[]);needed=required(roots)
        sagevalues={}
        print(json.dumps(dict(phase='exact_column_normalize_start',color=col['color'],
                              needed_nodes=len(needed),cached_nodes=len(values),seconds=time.perf_counter()-start)),flush=True)
        remaining={i:0 for i in needed}
        for i in needed:
            if nodes[i][0]!='rational_leaf':
                for child in nodes[i][1:]:remaining[child]=remaining.get(child,0)+1
        for i in roots:remaining[i]=remaining.get(i,0)+1
        for count,i in enumerate(needed):
            node=nodes[i]
            if node[0]=='rational_leaf':
                value=halve(node[1]) if args.square_parameters else node[1]
                values[i]=to_native(value) if args.flint else value
                if col['color']<args.sage_parity_colors:sagevalues[i]=value
            elif node[0]=='add':values[i]=values[node[1]]+values[node[2]]
            else:values[i]=values[node[1]]*values[node[2]]
            if node[0]!='rational_leaf' and col['color']<args.sage_parity_colors:
                sagevalues[i]=sagevalues[node[1]]+sagevalues[node[2]] if node[0]=='add' else sagevalues[node[1]]*sagevalues[node[2]]
            if node[0]!='rational_leaf':
                for child in node[1:]:
                    remaining[child]-=1
                    if remaining[child]==0:values.pop(child,None);sagevalues.pop(child,None)
            if count and count%1000==0:
                print(json.dumps(dict(phase='exact_column_normalize_progress',color=col['color'],
                                      nodes_done=count,nodes_total=len(needed),seconds=time.perf_counter()-start)),flush=True)
        coefficients=[[restore(from_native(values[i]) if args.flint else values[i]) if args.square_parameters else values[i] for i in row]
                      for row in col['defect_nodes']]
        if col['color']<args.sage_parity_colors:
            for i in roots:
                computed=from_native(values[i]) if args.flint else values[i]
                if computed!=sagevalues[i]:raise ArithmeticError('independent early-column Sage parity failed')
                parity_checks+=1
        columns.append(dict(color=col['color'],defect_coefficients=coefficients))
        counts=[len(f.numerator().dict())+len(f.denominator().dict()) for row in coefficients for f in row]
        report=dict(state_coordinate=args.component,colors_completed=len(columns),parameters_formal=['v','N'],
                    backend='native FLINT fmpz_mpoly_q' if args.flint else 'Sage fraction field',
                    independent_sage_coefficient_checks=parity_checks,
                    exact_coefficient_circuit_evaluation=True,fixed_Ahat_zero_checked=False,
                    source_third_pole_profile_proved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
        save(dict(field=K,columns=columns,report=report),str(OUT/f'{prefix}_colors{args.colors}_partial.sobj'))
        print(json.dumps(dict(phase='exact_column_normalized',color=col['color'],
                              coefficient_term_counts=counts,seconds=report['seconds'])),flush=True)
        values.clear()
    save(dict(field=K,columns=columns,report=report),str(OUT/f'{prefix}_colors{args.colors}.sobj'))
    (OUT/f'{prefix}_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
