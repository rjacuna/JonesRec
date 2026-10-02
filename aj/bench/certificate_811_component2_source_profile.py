"""Exact char0 pole-profile replay of original coupled second-axis columns.

Use independently normalized QQ(v,N,X3) source fractions. Distinct simple
negative-N poles are established by exact Laurent substitution and degree;
no sampled parameters are used. Residues/constant are native exact QQ(W,H).
The later kernel/source/finite-sum assembly remains a separate obligation.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,PolynomialRing,load,save,lcm,vector
from certificate_811_local import OUT
from certificate_811_flint_probe import load_backend

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14);ap.add_argument('--component',type=int,choices=[2,4],default=2)
    args=ap.parse_args();start=time.perf_counter()
    base=f'component{args.component}';profile_base=base+'_third' if args.component==4 else base
    data=load(str(OUT/f'{base}_second_normalized_columns_colors{args.colors}.sobj'))
    P=PolynomialRing(QQ,names=('W','H'));H=P.fraction_field();native=load_backend().RationalContext(2)
    def square_poly(poly):
        result={}
        for e,c in poly.dict().items():
            if e[0]%2 or e[1]%2:raise ArithmeticError('source coefficient outside QQ(v²,N²,X3)')
            result[(int(e[0])//2,int(e[1])//2,int(e[2]))]=c
        return result
    def substitute(poly,j,derivative=0):
        terms={}
        for (w,h,y),c in poly.items():
            if derivative:
                if not y:continue
                c*=y;y-=1
            e=(w,h) if j=='half' else (w-j*y,h-y)
            if j=='half':c*=QQ(1)/2**y
            terms[e]=terms.get(e,QQ(0))+c
        return {e:c for e,c in terms.items() if c}
    def ratio(n,d):
        if not d:raise ArithmeticError('zero original denominator in exact profile')
        if not n:return native.fraction({}, {(0,0):ZZ(1)})
        mw=min(e[0] for e in list(n)+list(d));mh=min(e[1] for e in list(n)+list(d))
        scale=lcm([c.denominator() for c in list(n.values())+list(d.values())])
        return native.fraction({(w-mw,h-mh):ZZ(c*scale) for (w,h),c in n.items()},
            {(w-mw,h-mh):ZZ(c*scale) for (w,h),c in d.items()})
    def rational(f):
        a,b=f.dictionaries();return H(P(a))/P(b)
    records=[];checks=0
    for col in data['columns']:
        color=col['color'];constant=[];residues={j:[] for j in range(2,color+2)};originals=[];half=[]
        for coordinate,f in enumerate(col['remainder_coefficients']):
            n=square_poly(f.numerator());d=square_poly(f.denominator())
            degree_n=max((e[2] for e in n),default=-1);degree_d=max(e[2] for e in d)
            if degree_n>degree_d:raise ArithmeticError('original source unbounded at infinity')
            roots=[];values={}
            for j in list(range(2,color+2))+(['half'] if args.component==4 else []):
                if substitute(d,j):
                    values[j]=H(0)
                else:
                    derivative=substitute(d,j,1)
                    if not derivative:raise ArithmeticError('original source has repeated negative pole')
                    roots.append(j);values[j]=rational(ratio(substitute(n,j),derivative))
            if len(roots)!=degree_d:raise ArithmeticError('original source has additional pole outside recorded negative orbit')
            c=H(0)
            if degree_n==degree_d:
                leading_n={(w,h):a for (w,h,y),a in n.items() if y==degree_n}
                leading_d={(w,h):a for (w,h,y),a in d.items() if y==degree_d}
                c=rational(ratio(leading_n,leading_d))
            constant.append(c)
            if args.component==4:half.append(values['half'])
            for j in residues:residues[j].append(values[j])
            originals.append(dict(coordinate=coordinate,source_artifact=f'{base}_second_normalized_columns_colors{args.colors}.sobj',negative_simple_poles=roots,denominator_X3_degree=degree_d,numerator_X3_degree=degree_n))
            checks+=1
        records.append(dict(color=color,constant=vector(H,constant),negative_residues={j:vector(H,row) for j,row in residues.items()},original_fraction_records=originals,half_residues=vector(H,half)))
        print(json.dumps(dict(phase='exact_original_source_pole_profile',color=color,coordinates_checked=checks,seconds=time.perf_counter()-start)),flush=True)
        save(dict(field=H,columns=records,exact_original_source_profiles=True,lean_kernel_checked=False,ann_all_proved=False),str(OUT/f'{profile_base}_source_pole_profile_colors{args.colors}_partial.sobj'))
    report=dict(colors=len(records),coordinates_checked=checks,ghost_half_pole_retained=args.component==4,formal_parameters=['v','N','X3'],exact_char0_source_denominator_profiles=True,exact_residue_and_infinity_extraction=True,third_circuit_coefficient_correspondence_checked=False,source_profile_induction_kernel_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=H,columns=records,report=report),str(OUT/f'{profile_base}_source_pole_profile_colors{args.colors}.sobj'))
    (OUT/f'{profile_base}_source_pole_profile_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)

if __name__=='__main__':main()
