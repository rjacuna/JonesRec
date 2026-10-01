"""Bounded finite-field cofactor lifting experiment, never a symbolic proof.

Prepare knot sequence specializations as one vectorized batch; discover each
bounded right factor; normalize the primitive left quotient at a fixed
coefficient; fit rational-q coefficient functions and check held-out samples.
All sequence extension is conditional on the stored input recurrence.
"""
import json
import time
from sage.all import GF, PolynomialRing, matrix


def rational_fit(training, heldout, prime, numerator_degree=10, denominator_degree=10):
    """Homogeneous rational interpolation, with independent held-out checks.

    All polynomial identities at supplied samples are checked exactly in F_p.
    A successful fit is still only discovery evidence. When the interpolation
    has several solutions, try its basis (after gcd reduction) and report that
    ambiguity explicitly instead of asserting unique reconstruction.
    """
    if len({x for x,y in training}) != len(training):
        raise ValueError('training abscissae must be distinct')
    if numerator_degree<0 or denominator_degree<0:
        raise ValueError('nonnegative interpolation degrees required')
    F=GF(prime)
    R=PolynomialRing(F,'q')
    rows=[]
    for x,y in training:
        x,y=F(x),F(y)
        rows.append([x**i for i in range(numerator_degree+1)]+
                    [-y*x**i for i in range(denominator_degree+1)])
    V=matrix(F,len(rows),numerator_degree+denominator_degree+2,sum(rows,[]))
    kernel=V.right_kernel()
    candidates=[]
    for v in kernel.basis():
        num=R(list(v[:numerator_degree+1]))
        den=R(list(v[numerator_degree+1:]))
        if not den:continue
        f=R.fraction_field()(num)/den
        if any(not f.denominator()(F(x)) or
               f.numerator()(F(x)) != F(y)*f.denominator()(F(x)) for x,y in training):
            continue
        failures=[int(x) for x,y in heldout if not f.denominator()(F(x)) or
                  f.numerator()(F(x)) != F(y)*f.denominator()(F(x))]
        candidates.append((f,failures))
    if not candidates:
        return dict(status='no_training_fit',parameter_dimension=int(kernel.dimension()))
    candidates.sort(key=lambda item:(len(item[1]),item[0].numerator().degree()+item[0].denominator().degree()))
    f,failures=candidates[0]
    return dict(status='heldout_failed' if failures else 'samples_passed_not_symbolic',
                parameter_dimension=int(kernel.dimension()),failed_samples=failures,
                numerator=[int(c) for c in f.numerator().list()],
                denominator=[int(c) for c in f.denominator().list()],
                numerator_degree=int(f.numerator().degree()),denominator_degree=int(f.denominator().degree()))


def fit_cofactor_samples(samples, prime, normalization=(2,42), degree=10, training_count=21):
    """Normalize a fixed coefficient and profile all coefficient fits."""
    normalized=[]
    for sample in samples:
        coefficients=sample['primitive_quotient_coefficients']
        polys=[dict(a['terms']) for a in coefficients]
        b,j=normalization
        scalar=polys[b].get(j,0)%prime
        if not scalar:
            raise ValueError('normalizing coefficient vanished; this sample must be skipped')
        scalar_inverse=pow(scalar,-1,prime)
        normalized.append((sample['q_sample'],[{int(i):int(c)*scalar_inverse%prime for i,c in p.items()} for p in polys]))
    if len(normalized)<training_count+2:
        raise ValueError('need the training samples and at least two held-out samples')
    cells=[(b,j) for b in range(len(normalized[0][1]))
           for j in range(max(max(p,default=0) for _,ps in normalized for p in ps)+1)]
    fits=[]
    for b,j in cells:
        values=[(x,ps[b].get(j,0)) for x,ps in normalized]
        fit=rational_fit(values[:training_count],values[training_count:],prime,degree,degree)
        fits.append(dict(e_order=b,q_degree=j,**fit))
    return dict(scope='finite-field discovery profile; no symbolic identity or all-index proof',
                prime=prime,normalization=list(normalization),degree_bound=degree,
                training_samples=[x for x,_ in normalized[:training_count]],
                heldout_samples=[x for x,_ in normalized[training_count:]],
                coefficients=len(fits),passed=sum(f['status']=='samples_passed_not_symbolic' for f in fits),
                failed=sum(f['status']!='samples_passed_not_symbolic' for f in fits),fits=fits)


def main(argv=None):
    import argparse
    from pathlib import Path
    import numpy as np
    from qholo import load_J,eval_laurent,habiro_C_at,extend_C_at,load_recC,order_ok
    from pretty import load
    from factor_scout import scout
    from factor_lift_probe import quotient_profile
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('knot')
    ap.add_argument('--prime',type=int,default=1073754191)
    ap.add_argument('--samples',default='2:25',help='start:stop exclusive')
    ap.add_argument('--terms',type=int,default=600)
    ap.add_argument('--E-order',type=int,default=9)
    ap.add_argument('--Q-degree',type=int,default=44)
    ap.add_argument('--fit-degree',type=int,default=10)
    ap.add_argument('--normalization',default='2,42')
    ap.add_argument('--output',required=True,type=Path)
    args=ap.parse_args(argv)
    first,last=map(int,args.samples.split(':'))
    qs=np.array(list(range(first,last)),dtype=np.int64)
    if len(qs)<2*args.fit_degree+3:
        ap.error('at least 2*fit-degree+3 samples required')
    start=time.perf_counter()
    J,_=load_J(args.knot)
    good=order_ok(qs,args.prime,2*len(J)+1) & (qs % args.prime != 0)
    skipped=[dict(q=int(g),reason='small multiplicative order invalidates Habiro transform')
             for g in qs[~good]]
    qs=qs[good]
    if not len(qs):raise ValueError('no good Habiro specialization')
    C=habiro_C_at(eval_laurent(J,qs,args.prime),qs,args.prime)
    initial=len(C)
    if args.terms>initial:
        rec=load_recC(args.knot)
        try:
            C=extend_C_at(C,rec,qs,args.prime,args.terms-1)
        except ZeroDivisionError:
            # Keep the fast batch path when possible. A single singular
            # extension point must not invalidate all other specializations.
            extended,kept=[],[]
            for col,g in enumerate(qs):
                try:
                    extended.append(extend_C_at(C[:,col:col+1],rec,qs[col:col+1],args.prime,args.terms-1))
                    kept.append(int(g))
                except ZeroDivisionError as exc:
                    skipped.append(dict(q=int(g),reason=str(exc)))
            if not extended:raise ValueError('no nonsingular recurrence extension sample')
            C=np.concatenate(extended,axis=1)
            qs=np.array(kept,dtype=np.int64)
    else:C=C[:args.terms]
    preparation_seconds=time.perf_counter()-start
    print(json.dumps(dict(event='vectorized_preparation',samples=len(qs),seconds=preparation_seconds)),flush=True)
    P,_=load(args.knot,'C')
    results=[]
    args.output.parent.mkdir(parents=True,exist_ok=True)
    for col,g in enumerate(qs):
        report=scout(C[:,col],args.E_order,args.Q_degree,int(g),args.prime)
        try:
            profile=quotient_profile(P,report)
            b,j=map(int,args.normalization.split(','))
            if not dict(profile['primitive_quotient_coefficients'][b]['terms']).get(j):
                raise ValueError('normalization coefficient vanished')
            results.append(profile)
            print(json.dumps(dict(event='sample',q=int(g),kernel_dimension=report['kernel_dimension'],
                seconds=report['seconds'],cofactor_degrees=[p['degree'] for p in profile['primitive_quotient_coefficients']])),flush=True)
        except (ValueError,ArithmeticError) as exc:
            skipped.append(dict(q=int(g),reason=str(exc)))
            print(json.dumps(dict(event='skipped',q=int(g),reason=str(exc))),flush=True)
        # Save each finished sample so interruption never loses expensive work.
        args.output.write_text(json.dumps(dict(knot=args.knot,scope='modular discovery under input annihilation premise',
            honest_terms=initial,extended_terms=len(C),preparation_seconds=preparation_seconds,
            samples=results,skipped=skipped)))
    result=json.loads(args.output.read_text())
    if len(results)>=2*args.fit_degree+3:
        result['fit_profile']=fit_cofactor_samples(results,args.prime,tuple(map(int,args.normalization.split(','))),
                                                   args.fit_degree,2*args.fit_degree+1)
        print(json.dumps({k:v for k,v in result['fit_profile'].items() if k!='fits'}),flush=True)
    else:result['fit_status']='insufficient_good_samples'
    result['total_seconds']=time.perf_counter()-start
    args.output.write_text(json.dumps(result,indent=2))
    return result


if __name__=='__main__':main()
