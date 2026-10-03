"""Genuine born3 finite-moment color and coupled-forcing reduction pilot.

Every coefficient comes from the original eleven-source and every finite
identity uses its actual n2/n3 lattice, lower face, and diagonal terminal.
This is an exact finite-field search, not an annihilation premise.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--count',type=int,default=8)
    ap.add_argument('--start',type=int,default=0)
    ap.add_argument('--forcing-start',type=int,default=0)
    ap.add_argument('--forcing-count',type=int,default=4)
    ap.add_argument('--char0',action='store_true',help='original QQ(v,N)(Y) coefficient identities, no finite-field source substitution')
    args=ap.parse_args();start=time.perf_counter()
    if not 0<=args.count<=64 or not 0<=args.forcing_count<=64:raise ValueError('bounded children retain at most64 color or forcing rows')
    if args.char0 and args.forcing_count:raise ValueError('characteristic-zero coefficient pilot retains the original third forcing separately')
    path=OUT/'actual_integrated_birth_strata.sobj';births=load(str(path))
    born=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    if args.char0:
        constants=PolynomialRing(QQ,['v','N']);F=constants.fraction_field();v,N=map(F,constants.gens())
    else:F=GF(1000003);v=F(4);N=v**2
    P=PolynomialRing(F,'X2');K=P.fraction_field();Y=K(P.gen())
    q=v**2;e=N**2;x0=q*e;p=1/(v**4*e);s=1/q;dim=11
    def original(f,NN):
        def poly(a):
            if any(x or z or y%2 for (_,_,x,y,z) in a.dict()):raise ArithmeticError('genuine born3 coefficient has an unsquared/born index')
            return sum((K(F(c)*v**a*NN**b)*Y**(y//2) for (a,b,x,y,z),c in a.dict().items()),K(0))
        den=poly(f.denominator())
        if not den:raise ArithmeticError('original born3 denominator specializes identically to zero')
        return poly(f.numerator())/den
    M=born['readout_transports'][1].apply_map(lambda f:original(f,N)).change_ring(K)
    C=born['readout_transports'][3].apply_map(lambda f:original(f,N)).change_ring(K)
    Mnext=born['readout_transports'][1].apply_map(lambda f:original(f,v*N)).change_ring(K)
    Cnext=born['readout_transports'][3].apply_map(lambda f:original(f,v*N)).change_ring(K)
    def at(f,y):
        den=f.denominator()(y)
        if not den:raise ArithmeticError('actual born3 rational guard fails')
        return F(f.numerator()(y))/den
    def shifted(f):return K(f.numerator()(q*Y))/f.denominator()(q*Y)
    def delta(b):return b.apply_map(shifted)*M-b
    def pole(f,y):
        den=f.denominator();order=0
        while not den(y):den,rem=den.quo_rem(P.gen()-y);order+=1
        return order,F(f.numerator()(y))/den(y) if order else F(0)
    def solve_image(A,lead):
        rows=list(A.transpose().pivots());cols=list(A.pivots())
        out=vector(F,dim);weights=vector(F,[lead[j] for j in cols])*A.matrix_from_rows_and_columns(rows,cols).inverse()
        for i,w in zip(rows,weights):out[i]=w
        if out*A!=lead:raise ArithmeticError('genuine born3 pole outside original index image')
        return out
    def leading_at_infinity(f):
        a,b=f.numerator(),f.denominator()
        if a.degree()>b.degree():raise ArithmeticError('born3 source index has positive infinity degree')
        return F(a.leading_coefficient()/b.leading_coefficient()) if a.degree()==b.degree() else F(0)
    Mi=M.apply_map(leading_at_infinity).change_ring(F)
    infinity_ops={}
    def positive_parts(A,point):
        two=A.apply_map(lambda f:at(f*(Y-point)**2,point)).change_ring(F)
        one=matrix(F,dim,dim,[at((f-K(c)/(Y-point)**2)*(Y-point),point) for f,c in zip(A.list(),two.list())])
        return two,one
    P2,P1=positive_parts(C,q*x0);Mp=M.apply_map(lambda f:at(f,x0)).change_ring(F);Md=M.apply_map(lambda f:at(f.derivative(),x0)).change_ring(F)
    if any((P2*Mp).list()):raise ArithmeticError('born3 moving double pole leaves a genuine future double moment')
    R=P1*Mp/q+P2*Md/q**2;future_rows=list(R.transpose().pivots());future_old=R.matrix_from_rows(future_rows)
    cols=list(future_old.pivots());inv=future_old.matrix_from_columns(cols).inverse()
    if R!=R.matrix_from_columns(cols)*inv*future_old:raise ArithmeticError('born3 future source image coverage fails')
    Q2,Q1=positive_parts(Cnext,q**2*x0)
    Np=Mnext.apply_map(lambda f:at(f,q*x0)).change_ring(F);Nd=Mnext.apply_map(lambda f:at(f.derivative(),q*x0)).change_ring(F)
    if any((Q2*Np).list()):raise ArithmeticError('next born3 moving double pole leaves a genuine future double moment')
    Rnext=Q1*Np/q+Q2*Nd/q**2;future_new=Rnext.matrix_from_rows(future_rows)
    newcols=list(future_new.pivots())
    if len(newcols)!=len(future_rows) or Rnext!=Rnext.matrix_from_columns(newcols)*future_new.matrix_from_columns(newcols).inverse()*future_new:
        raise ArithmeticError('next born3 future image dimension/coverage differs')
    staircase=future_new*R;double_product=future_new*P2
    if any(staircase.list()) or any(double_product.list()):raise ArithmeticError('born3 future source image needs a higher genuine moment')
    shapes=[K(1),Y,K(1)/(Y-p),K(1)/(Y-s),K(1)/(Y-s)**2,K(1)/(Y-x0)]
    next_shapes=[K(1),Y,K(1)/(Y-p/q),K(1)/(Y-s),K(1)/(Y-s)**2,K(1)/(Y-q*x0)]
    def decompose(row):
        coefficients=[]
        for f in row:
            a,_=f.numerator().quo_rem(f.denominator())
            if a.degree()>1:raise ArithmeticError('genuine born3 remaining polynomial exceeds retained degree1')
            two=at(f*(Y-s)**2,s)
            cs=[F(a[0]),F(a[1]),at(f*(Y-p),p),at((f-K(two)/(Y-s)**2)*(Y-s),s),two,at(f*(Y-x0),x0)]
            if f!=sum((K(c)*h for c,h in zip(cs,shapes)),K(0)):
                save(dict(original_row=row,unretained_fraction=f,denominator_factors=list(f.denominator().factor())),str(OUT/'actual_integrated_born3_final_color_unretained.sobj'))
                raise ArithmeticError('genuine born3 forcing has an unretained pole')
            coefficients.append(cs)
        ordinary=vector(F,[cs[j] for j in range(5) for cs in coefficients]);lead=vector(F,[cs[5] for cs in coefficients])
        weights=vector(F,[lead[j] for j in cols])*inv
        if weights*future_old!=lead:raise ArithmeticError('genuine born3 forcing outside retained future image')
        return vector(F,list(ordinary)+list(weights)),vector(F,[cs[j] for j in range(6) for cs in coefficients])
    def reduce(row):
        remaining=vector(K,row);flux=vector(K,dim)
        negative=p/q
        while any(not f.denominator()(negative) for f in remaining):
            parts=[pole(f,negative) for f in remaining];order=max(a for a,b in parts)
            if order>2:raise ArithmeticError('born3 negative-pole order exceeds2')
            lead=vector(F,[b if a==order else 0 for a,b in parts]);A=M.apply_map(lambda f:at(f,negative)).change_ring(F)
            weights=solve_image(A,q**order*lead)
            piece=weights.change_ring(K)*(K(1)/(Y-p)**order-1/(x0-p)**order)
            flux+=piece;remaining-=delta(piece)
            if max(a for a,b in map(lambda f:pole(f,negative),remaining))>=order:raise ArithmeticError('born3 negative pole did not decrease')
        for positive in [q*p,q*x0]:
            while any(not f.denominator()(positive) for f in remaining):
                parts=[pole(f,positive) for f in remaining];order=max(a for a,b in parts)
                if order>3:raise ArithmeticError('born3 positive-pole order exceeds3')
                weights=-vector(F,[b if a==order else 0 for a,b in parts])
                piece=weights.change_ring(K)*(K(1)/(Y-positive)**order-1/(x0-positive)**order)
                flux+=piece;remaining-=delta(piece)
                if max(a for a,b in map(lambda f:pole(f,positive),remaining))>=order:raise ArithmeticError('born3 positive pole did not decrease')
        while True:
            polynomials=[f.numerator().quo_rem(f.denominator())[0] for f in remaining];order=max(a.degree() for a in polynomials)
            if order<=1:break
            if order>3:raise ArithmeticError('born3 polynomial source degree exceeds3')
            if order not in infinity_ops:
                A=q**order*Mi-matrix.identity(F,dim)
                if A.rank()!=dim:raise ArithmeticError('born3 polynomial degree has an unretained infinity resonance')
                infinity_ops[order]=A.inverse()
            weights=vector(F,[a[order] for a in polynomials])*infinity_ops[order]
            piece=weights.change_ring(K)*(Y**order-x0**order)
            flux+=piece;remaining-=delta(piece)
        coefficients,raw=decompose(remaining)
        reconstruction=vector(K,[sum((K(raw[j*dim+i])*h for j,h in enumerate(shapes)),K(0)) for i in range(dim)])
        if row!=delta(flux)+reconstruction:raise ArithmeticError('original born3 reduced row identity fails')
        if any(at(f,x0) for f in flux):raise ArithmeticError('born3 flux loses original future normalization')
        lower=flux.apply_map(lambda f:at(f,F(1))).change_ring(F)
        upper=(flux.apply_map(shifted)*M).apply_map(lambda f:at(f,e)).change_ring(F)
        return coefficients,flux,-lower,upper
    selection=[0,1,2,4,5,6,7,8,10,11,15]
    states=None if args.char0 else {n:{r['indices'][1]:vector(F,[r['state'][i] for i in selection]) for r in born['actual_source_states'] if r['n']==n} for n in [2,3]}
    if states is not None:
        for k in range(2):
            if M.apply_map(lambda f:at(f,q**k)).change_ring(F)*states[2][k]!=states[2][k+1]:raise ArithmeticError('actual born3 strict K2 source law fails')
        for k in range(3):
            if C.apply_map(lambda f:at(f,q**k)).change_ring(F)*states[2][k]!=states[3][k]:raise ArithmeticError('actual born3 old-box color source law fails')
    D=Mnext.apply_map(lambda f:at(f,e)).change_ring(F)*C.apply_map(lambda f:at(f,e)).change_ring(F)
    if states is not None and D*states[2][2]!=states[3][3]:raise ArithmeticError('genuine born3 diagonal terminal source law fails')
    def moments(ss,hs,future):
        raw=vector(F,len(hs)*dim)
        for k,t in ss.items():
            for j,h in enumerate(hs):raw[j*dim:(j+1)*dim]+=at(h,q**k)*t
        return vector(F,list(raw[:5*dim])+list(future*raw[5*dim:]))
    old_moments=None if states is None else moments(states[2],shapes,future_old)
    new_moments=None if states is None else moments(states[3],next_shapes,future_new)
    specs=[dict(shape=j,coordinate=i,weight=vector(F,[int(a==i) for a in range(dim)])) for j in range(5) for i in range(dim)]
    specs += [dict(shape=5,coordinate=i,weight=future_new.row(i)) for i in range(len(future_rows))]
    color_records=[]
    for spec in specs[args.start:args.start+args.count]:
        j,i,w=spec['shape'],spec['coordinate'],spec['weight'];original_row=next_shapes[j]*(w.change_ring(K)*C)
        coeff,flux,lower,upper=reduce(original_row)
        terminal=upper+at(next_shapes[j],q*e)*(w*D)
        actual=None
        if states is not None:
            actual=sum((at(next_shapes[j],q**k)*w.dot_product(t) for k,t in states[3].items()),F(0))
            predicted=coeff.dot_product(old_moments)+lower.dot_product(states[2][0])+terminal.dot_product(states[2][2])
            if actual!=predicted:raise ArithmeticError('genuine born3 finite moment color identity fails')
        color_records.append(dict(shape=j,coordinate=i,original_color_row11=original_row,coefficients=coeff,flux11=flux,
            lower11_row=lower,terminal11_row=terminal,canonical_upper11_row=upper,actual_value=None if actual is None else int(actual)))
    manifestpath=OUT/'actual_integrated_final_color_moment_full_zero_future_n2_shards/manifest.json';manifest=json.loads(manifestpath.read_text())
    forcing_records=[];seen=0
    def forcing(f):
        def constant(c):
            if c.numerator().degree()>0 or c.denominator().degree()>0:raise ArithmeticError('original born3 forcing retains a third-index parameter')
            return F(c.numerator()[0])/c.denominator()[0]
        def poly(a):return P([constant(c) for c in a.list()])
        return K(poly(f.numerator()))/poly(f.denominator())
    for shard in manifest['shards']:
        if seen>=args.forcing_start+args.forcing_count:break
        if seen+shard['row_count']<=args.forcing_start:seen+=shard['row_count'];continue
        sp=Path(shard['path'])
        if hashlib.sha256(sp.read_bytes()).hexdigest()!=shard['sha256']:raise ArithmeticError('immutable original third-color shard changed')
        payload=load(str(sp))
        for r in payload['records']:
            index=seen;seen+=1
            if not args.forcing_start<=index<args.forcing_start+args.forcing_count:continue
            row=r['actual_old_born3_box11_row'].apply_map(forcing).change_ring(K)
            coeff,flux,lower,upper=reduce(row)
            lower+=r['actual_old_born3_lower11_row'].apply_map(forcing).apply_map(lambda f:at(f,F(1))).change_ring(F)
            upper+=r['actual_old_born3_terminal11_row'].apply_map(forcing).apply_map(lambda f:at(f,e)).change_ring(F)
            predicted=coeff.dot_product(old_moments)+lower.dot_product(states[2][0])+upper.dot_product(states[2][2])
            if predicted!=F(r['actual_old_born3_total']):raise ArithmeticError('genuine born3 forcing with both actual faces fails')
            forcing_records.append(dict(third_color_row=index,original_box11_row=row,coefficients=coeff,flux11=flux,
                lower11_row=lower,terminal11_row=upper,actual_value=int(predicted)))
        del payload
    report=dict(status='genuine_born3_finite_moment_color_and_forcing_pilot',n=None if args.char0 else 2,next_n=None if args.char0 else 3,
        v='formal v' if args.char0 else 4,N='formal N' if args.char0 else 16,prime=0 if args.char0 else 1000003,
        source_dimension=11,ordinary_moment_shapes=5,future_source_image_dimension=len(future_rows),moment_dimension=55+len(future_rows),
        future_double_product_zero=True,future_staircase_product_zero=True,
        checked_color_start=args.start,checked_color_rows=len(color_records),total_color_rows=len(specs),
        checked_forcing_start=args.forcing_start,checked_forcing_rows=len(forcing_records),durable_third_color_rows=manifest['completed_rows'],
        actual_lower_and_diagonal_terminal_retained=True,characteristic_zero=args.char0,actual_n2_lattice_replayed=states is not None,
        complete_augmented_color_system=False,stable_raw_target_submodule_checked=False,ann_all_proved=False,
        source_artifact=dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()),seconds=time.perf_counter()-start)
    stem='actual_integrated_born3_final_color_pilot_'+str(args.start)+'_'+str(args.count)+'_forcing_'+str(args.forcing_start)+'_'+str(args.forcing_count)+('_char0' if args.char0 else '_n2')
    payload=dict(report=report,M=M,C=C,D=D,shapes=shapes,next_shapes=next_shapes,future_old=future_old,future_new=future_new,
        old_moments=old_moments,new_moments=new_moments,color_records=color_records,forcing_records=forcing_records)
    savedpath=OUT/(stem+'.sobj');temporary=OUT/(stem+'_writing.sobj')
    save(payload,str(temporary))
    if load(str(temporary))!=payload:raise ArithmeticError('atomic born3 color/forcing literal save/load readback fails')
    temporary.replace(savedpath)
    report.update(atomic_literal_readback=True,coefficient_artifact=dict(path=str(savedpath),sha256=hashlib.sha256(savedpath.read_bytes()).hexdigest(),bytes=savedpath.stat().st_size))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
