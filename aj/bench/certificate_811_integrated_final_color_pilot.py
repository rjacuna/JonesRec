"""Actual finite third-moment color rows with every genuine boundary retained.

This is the first step toward a complete finite color system. It derives
coefficient identities from the original coupled174 laws, checks the real
n2 to n3 finite sums, and binds the newly created top to the separate born3
k2 box. A row that needs a larger moment chart is retained explicitly; no
residual recurrence, independent target zero, or Ann premise is assumed.
"""
import argparse
import hashlib
import json
import sys
import time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj'), str(ROOT/'aj/bench')]
from sage.all import load, save, matrix, vector
from certificate_811_local import OUT


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--spec', action='append', help='new moment shape:source coordinate')
    ap.add_argument('--extra-row',action='append',type=int,help='double-frame residue-space row')
    ap.add_argument('--try-frame-jet',action='store_true')
    ap.add_argument('--all-color-rows',action='store_true',help='bounded complete882 moment batch')
    ap.add_argument('--fold-born3-color',action='store_true',help='derive all forcing on actual old born3 box')
    ap.add_argument('--retain-zero-moment',action='store_true',help='retain genuine simple-zero moments; reduce higher zero orders exactly')
    ap.add_argument('--retain-future-moment',action='store_true',help='retain the exact future-pole source image row space')
    ap.add_argument('--future-row',action='append',type=int,help='future-pole source-image moment row')
    ap.add_argument('--resume',action='store_true',help='resume only the immutable completed all-row prefix')
    ap.add_argument('--count',type=int,default=64,help='at most64 all-row transitions per shared-lane child')
    args = ap.parse_args(); start = time.perf_counter()
    if not 1<=args.count<=64:raise ValueError('shared-lane chunks contain between1 and64 new rows')
    if args.resume and not args.all_color_rows:raise ValueError('resume applies only to the complete all-row chart')
    specifications = [tuple(map(int, s.split(':'))) for s in args.spec] if args.spec else [
        (0,0), (0,130), (0,162), (0,173), (4,0)]
    if args.retain_future_moment and not args.retain_zero_moment:raise ValueError('future chart retains the genuine zero family too')
    if not args.all_color_rows and (len(specifications)+len(args.extra_row or [])+len(args.future_row or [])>8 or any(not 0<=s<(7 if args.retain_zero_moment else 6) or not 0<=i<174 for s,i in specifications)):
        raise ValueError('bounded pilot accepts at most eight shape/source rows')
    if args.all_color_rows:specifications=[(j,i) for j in list(range(5))+([6] if args.retain_zero_moment else []) for i in range(174)]
    stem='actual_integrated_final_color_moment_'+('full' if args.all_color_rows else 'pilot_folded' if args.fold_born3_color else 'pilot')+'_n2'
    if args.retain_zero_moment:stem=stem.replace('_n2','_zero_n2')
    if args.retain_future_moment:stem=stem.replace('_n2','_future_n2')
    rawpath=ROOT/'out/qholo/8_11_ahat.json'
    if hashlib.sha256(rawpath.read_bytes()).hexdigest()!='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41':
        raise ArithmeticError('fixed original raw operator changed')
    paths = [OUT/'actual_integrated_third_coupled_n2.sobj',
             OUT/'actual_integrated_third_color_n2.sobj',
             OUT/'actual_integrated_third_source_only_n3.sobj',
             OUT/'actual_integrated_second_source_chart_n3.sobj',
             OUT/'actual_integrated_third_endpoint_bridge.sobj',
             OUT/'actual_integrated_birth_strata.sobj']
    source, color, next_source, next_chart, endpoint, births = [load(str(p)) for p in paths]
    M = source['coupled_third_transport174']; C = color['coupled_color_transport174']
    K = M.base_ring(); P = K.ring(); F = P.base_ring(); Z = P.gen()
    v=F(4); n=2; N=v**n; q=v**2; e=N**2; x0=q*e; Nnew=v*N
    p=1/(v**4*N**2); s=1/q; u=F(1)/2; dim=174
    shapes = [K(1),K(1)/(Z-p),K(1)/(Z-s),K(1)/(Z-s)**2,
              K(1)/(Z-u),K(1)/(Z-u)**2]
    new_shapes = [K(1),K(1)/(Z-p/q),K(1)/(Z-s),K(1)/(Z-s)**2,
                  K(1)/(Z-u),K(1)/(Z-u)**2]
    if args.retain_zero_moment:
        shapes.append(K(1)/Z);new_shapes.append(K(1)/Z)
    if args.retain_future_moment:
        shapes.append(K(1)/(Z-x0));new_shapes.append(K(1)/(Z-q*x0))

    def at(f,z):
        d=f.denominator()(z)
        if not d: raise ArithmeticError('actual finite color original rational guard fails')
        return F(f.numerator()(z))/d
    def shift(f):return K(f.numerator()(q*Z))/f.denominator()(q*Z)
    def delta(flux):return flux.apply_map(shift)*M-flux
    def pole(f,z):
        den=f.denominator(); order=0
        while not den(z):
            den,rem=den.quo_rem(Z-z)
            if rem: raise ArithmeticError('actual color pole division is inexact')
            order+=1
        return order,F(f.numerator()(z))/den(z) if order else F(0)
    def image_solve(A, lead):
        rows=list(A.transpose().pivots()); cols=list(A.pivots())
        inverse=A.matrix_from_rows_and_columns(rows,cols).inverse()
        out=vector(F,dim); weights=vector(F,[lead[j] for j in cols])*inverse
        for i,w in zip(rows,weights):out[i]=w
        if out*A!=lead: raise ArithmeticError('actual color residue outside original third-source image')
        return out
    def decompose(row):
        grouped=[]
        for f in row:
            polynomial,_=f.numerator().quo_rem(f.denominator())
            if polynomial.degree()>0:
                raise ArithmeticError('actual color source requires additional polynomial moments')
            c0=F(polynomial[0]); cp=at(f*(Z-p),p)
            c2=at(f*(Z-s)**2,s); c1=at((f-K(c2)/(Z-s)**2)*(Z-s),s)
            cu2=at(f*(Z-u)**2,u); cu1=at((f-K(cu2)/(Z-u)**2)*(Z-u),u)
            cs=[c0,cp,c1,c2,cu1,cu2]
            if args.retain_zero_moment:cs.append(at(f*Z,F(0)))
            if args.retain_future_moment:cs.append(at(f*(Z-x0),x0))
            if f != sum((K(c)*h for c,h in zip(cs,shapes)),K(0)):
                save(dict(spec=spec,original_fraction=f,retained_coefficients=cs,
                          original_pole_factors=list(f.denominator().factor()),
                          completed_records=records),str(OUT/(stem+'_unretained.sobj')))
                print(json.dumps(dict(phase='actual_color_unretained_pole',spec={k:spec[k] for k in ['shape','coordinate','kind']},
                                      denominator_factors=[dict(factor=str(a),power=int(b)) for a,b in f.denominator().factor()])),flush=True)
                raise ArithmeticError('actual color source has an unretained pole family')
            grouped.append(cs)
        return vector(F,[cs[j] for j in range(len(shapes)) for cs in grouped])
    def reconstruct(cs):
        return vector(K,[sum((K(cs[j*dim+i])*h for j,h in enumerate(shapes)),K(0))
                         for i in range(dim)])
    zero_operators={}
    def reduce(row):
        remaining=vector(K,row); flux=vector(K,dim)
        negative=p/q
        while any(not f.denominator()(negative) for f in remaining):
            poles=[pole(f,negative) for f in remaining]; order=max(a for a,b in poles)
            if order>2: raise ArithmeticError('bounded color pilot exceeds negative-pole order2')
            lead=vector(F,[b if a==order else 0 for a,b in poles])
            A=M.apply_map(lambda f:at(f,negative)).change_ring(F)
            coefficient=image_solve(A,q**order*lead)
            piece=coefficient.change_ring(K)*(K(1)/(Z-q*negative)**order-1/(x0-q*negative)**order)
            flux+=piece;remaining-=delta(piece)
            if max(a for a,b in [pole(f,negative) for f in remaining])>=order:
                raise ArithmeticError('actual color negative pole did not decrease')
        positive=q**2*e
        while any(not f.denominator()(positive) for f in remaining):
            poles=[pole(f,positive) for f in remaining]; order=max(a for a,b in poles)
            if order>2: raise ArithmeticError('bounded color pilot exceeds positive-pole order2')
            coefficient=-vector(F,[b if a==order else 0 for a,b in poles])
            piece=coefficient.change_ring(K)*(K(1)/(Z-positive)**order-1/(x0-positive)**order)
            flux+=piece;remaining-=delta(piece)
            if max(a for a,b in [pole(f,positive) for f in remaining])>=order:
                raise ArithmeticError('actual color positive pole did not decrease')
        if args.retain_zero_moment:
            # The simple-zero cokernel is a genuine finite moment. Higher
            # orders use the literal source leading operator, never an
            # asserted source relation or an independent residual zero.
            while max(a for a,b in [pole(f,F(0)) for f in remaining])>1:
                poles=[pole(f,F(0)) for f in remaining];order=max(a for a,b in poles)
                if order>3:raise ArithmeticError('bounded color chart exceeds zero-pole order3')
                lead=vector(F,[b if a==order else 0 for a,b in poles])
                if order not in zero_operators:
                    A=M.apply_map(lambda f:at(f,F(0))).change_ring(F)/q**order-matrix.identity(F,dim)
                    if A.rank()!=dim:raise ArithmeticError('higher-zero source operator has an undeclared resonance')
                    zero_operators[order]=A.inverse()
                coefficient=lead*zero_operators[order]
                piece=coefficient.change_ring(K)*(K(1)/Z**order-1/x0**order)
                flux+=piece;remaining-=delta(piece)
                if max(a for a,b in [pole(f,F(0)) for f in remaining])>=order:
                    raise ArithmeticError('actual higher-zero pole did not decrease')
        # A frame moment times the original color pole has a double frame
        # pole. Its reduction must also cancel every pole at the strict
        # preimage u/q; a kernel condition alone does not cancel the jet.
        frame_order=max(a for a,b in [pole(f,u) for f in remaining])
        if frame_order==2 and args.try_frame_jet:
            w2=-vector(F,[b if a==2 else 0 for a,b in [pole(f,u) for f in remaining]])
            A=M.apply_map(lambda f:at(f,u/q)).change_ring(F)
            derivative=M.apply_map(lambda f:at(f.derivative(),u/q)).change_ring(F)
            if any(w2*A):raise ArithmeticError('double frame pole violates original preimage kernel')
            w1=image_solve(A,-w2*derivative/q)
            piece=w2.change_ring(K)*(K(1)/(Z-u)**2-1/(x0-u)**2)
            piece+=w1.change_ring(K)*(K(1)/(Z-u)-1/(x0-u))
            difference=delta(piece)
            if any(not f.denominator()(u/q) for f in difference):
                raise ArithmeticError('double frame flux retains a preimage jet pole')
            flux+=piece;remaining-=difference
            if max(a for a,b in [pole(f,u) for f in remaining])>=2:
                raise ArithmeticError('double frame color pole did not decrease')
        elif frame_order>2:
            raise ArithmeticError('bounded final color pilot requires higher frame jet order')
        coefficients=decompose(remaining)
        if row!=delta(flux)+reconstruct(coefficients):
            raise ArithmeticError('actual finite color row coefficient replay fails')
        if any(at(f,x0) for f in flux):raise ArithmeticError('actual color flux loses future normalization')
        lower=flux.apply_map(lambda f:at(f,F(1))).change_ring(F)
        canonical_upper=(flux.apply_map(shift)*M).apply_map(lambda f:at(f,e)).change_ring(F)
        return coefficients,flux,lower,canonical_upper

    old_states={r['k3']:r['state174'] for r in color['actual_old_states']}
    new_states={r['k3']:r['state174'] for r in next_source['actual_states']}
    for r in color['actual_new_states']:
        if r['state174']!=new_states[r['k3']]:
            raise ArithmeticError('new finite color state differs from independent source-only n3 lattice')
    def moments(states, hs):
        out=vector(F,len(hs)*dim)
        for k3,ss in states.items():
            z=v**(2*k3)
            for j,h in enumerate(hs):
                out[j*dim:(j+1)*dim] += at(h,z)*ss
        return out
    old_moments=moments(old_states,shapes); new_moments=moments(new_states,new_shapes)
    residue_old=C.apply_map(lambda f:at(f*(Z-u),u)).change_ring(F)
    frame_rows=list(residue_old.transpose().pivots())
    frame_old=residue_old.matrix_from_rows(frame_rows)
    frame_columns=list(frame_old.pivots())
    frame_inverse=frame_old.matrix_from_columns(frame_columns).inverse()
    if residue_old!=residue_old.matrix_from_columns(frame_columns)*frame_inverse*frame_old:
        raise ArithmeticError('actual double-frame residue-space image coverage fails')
    def frame_weights(lead):
        weights=vector(F,[lead[j] for j in frame_columns])*frame_inverse
        if weights*frame_old!=lead:
            raise ArithmeticError('actual color row escapes retained double-frame residue space')
        return weights
    frame_new=None
    future_old=future_new=None;future_rows=[]
    if args.extra_row or args.all_color_rows or args.retain_future_moment:
        cp=OUT/'actual_integrated_third_color_char0.sobj';generic=load(str(cp));paths.append(cp)
        gc=generic['coupled_color_transport174']
        vpowers={};npowers={}
        def next_specialize(f):
            def polynomial(poly):
                coefficients={}
                for (a,b,z),c in poly.dict().items():
                    if a not in vpowers:vpowers[a]=v**a
                    if b not in npowers:npowers[b]=Nnew**b
                    coefficients[int(z)]=coefficients.get(int(z),F(0))+F(c)*vpowers[a]*npowers[b]
                return P(coefficients)
            den=polynomial(f.denominator())
            if not den:raise ArithmeticError('next color original denominator specializes identically zero')
            return K(polynomial(f.numerator()))/den
        Cnext=gc.apply_map(next_specialize).change_ring(K)
        residue_next=Cnext.apply_map(lambda f:at(f*(Z-u),u)).change_ring(F)
        frame_new=residue_next.matrix_from_rows(frame_rows)
        next_columns=list(frame_new.pivots())
        if len(next_columns)!=len(frame_rows):raise ArithmeticError('double-frame residue rank changed at next color')
        next_inverse=frame_new.matrix_from_columns(next_columns).inverse()
        if residue_next!=residue_next.matrix_from_columns(next_columns)*next_inverse*frame_new:
            raise ArithmeticError('next double-frame residue-space image coverage fails')
        if any((frame_new*residue_old).list()):
            raise ArithmeticError('actual color residue staircase creates an undeclared triple frame pole')
        if args.retain_future_moment:
            def positive_parts(rC,point):
                double=rC.apply_map(lambda f:at(f*(Z-point)**2,point)).change_ring(F)
                simple=matrix(F,dim,dim,[at((f-K(c)/(Z-point)**2)*(Z-point),point)
                                         for f,c in zip(rC.list(),double.list())])
                return double,simple
            positive_double,positive_simple=positive_parts(C,q*x0)
            Mp=M.apply_map(lambda f:at(f,x0)).change_ring(F)
            Md=M.apply_map(lambda f:at(f.derivative(),x0)).change_ring(F)
            if any((positive_double*Mp).list()):raise ArithmeticError('moving double pole creates an unretained future double pole')
            future_source=positive_simple*Mp/q+positive_double*Md/q**2
            future_rows=list(future_source.transpose().pivots())
            future_old=future_source.matrix_from_rows(future_rows)
            future_columns=list(future_old.pivots())
            future_inverse=future_old.matrix_from_columns(future_columns).inverse()
            if future_source!=future_source.matrix_from_columns(future_columns)*future_inverse*future_old:
                raise ArithmeticError('original future-pole primitive image coverage fails')
            next_double,next_simple=positive_parts(Cnext,q**2*x0)
            Mnext=next_source['coupled_third_transport174']
            Mnp=Mnext.apply_map(lambda f:at(f,q*x0)).change_ring(F)
            Mnd=Mnext.apply_map(lambda f:at(f.derivative(),q*x0)).change_ring(F)
            if any((next_double*Mnp).list()):raise ArithmeticError('next moving double pole creates an unretained future double pole')
            next_future_source=next_simple*Mnp/q+next_double*Mnd/q**2
            future_new=next_future_source.matrix_from_rows(future_rows)
            next_future_columns=list(future_new.pivots())
            if len(next_future_columns)!=len(future_rows):raise ArithmeticError('future-pole primitive image rank changed at next color')
            next_future_inverse=future_new.matrix_from_columns(next_future_columns).inverse()
            if next_future_source!=next_future_source.matrix_from_columns(next_future_columns)*next_future_inverse*future_new:
                raise ArithmeticError('next future-pole primitive image coverage fails')
            def future_weights(lead):
                weights=vector(F,[lead[j] for j in future_columns])*future_inverse
                if weights*future_old!=lead:raise ArithmeticError('actual color row escapes retained future-pole primitive image space')
                return weights
            double_product=future_new*positive_double;simple_product=future_new*positive_simple
            future_staircase_product=future_new*future_source
            if any(double_product.list()) or any(future_staircase_product.list()):
                save(dict(future_source=future_source,next_future_source=next_future_source,
                          future_old=future_old,future_new=future_new,double_product=double_product,
                          simple_product=simple_product,future_staircase_product=future_staircase_product),str(OUT/(stem+'_future_staircase.sobj')))
                print(json.dumps(dict(phase='actual_future_moment_staircase_obstruction',dimension=len(future_rows),
                                      double_product_rank=int(double_product.rank()),simple_product_rank=int(simple_product.rank()))),flush=True)
                raise ArithmeticError('future-pole primitive image creates an undeclared higher future moment')
            if args.all_color_rows:args.future_row=list(range(len(future_rows)))
            if any(not 0<=i<len(future_rows) for i in args.future_row or []):raise ValueError('future-pole row out of range')
            print(json.dumps(dict(phase='actual_future_moment_source_image',dimension=len(future_rows),
                                  double_positive_principal_product_zero=True,next_future_primitive_product_zero=True,
                                  retained_simple_positive_principal_product_rank=int(simple_product.rank()),seconds=time.perf_counter()-start)),flush=True)
        if args.all_color_rows:args.extra_row=list(range(len(frame_rows)))
        if any(not 0<=i<len(frame_rows) for i in args.extra_row or []):raise ValueError('extra frame row out of range')
        del generic,gc,Cnext
    specs=[dict(shape=shape,coordinate=coordinate,weight=vector(F,[int(j==coordinate) for j in range(dim)]),kind='original_moment')
           for shape,coordinate in specifications]
    specs += [dict(shape=5,coordinate=i,weight=frame_new.row(i),kind='double_frame_residue_moment')
              for i in args.extra_row or []]
    specs += [dict(shape=7,coordinate=i,weight=future_new.row(i),kind='future_pole_source_image_moment')
              for i in args.future_row or []]
    old_compressed=vector(F,list(old_moments[:5*dim])+list(old_moments[6*dim:7*dim])+
                          list(frame_old*old_moments[5*dim:6*dim])+
                          (list(future_old*old_moments[7*dim:8*dim]) if args.retain_future_moment else []))
    new_compressed=None
    if frame_new is not None:
        new_compressed=vector(F,list(new_moments[:5*dim])+list(new_moments[6*dim:7*dim])+
                              list(frame_new*new_moments[5*dim:6*dim])+
                              (list(future_new*new_moments[7*dim:8*dim]) if args.retain_future_moment else []))
    # The true new top is an actual born3 k2 box and its two remaining faces,
    # not a vector padded over the old k3 box.
    Yfield=next_chart['retained_basis'].base_ring(); Y=Yfield.ring().gen()
    def scalar_Y(f):
        # Sparse moment B has no formal-Z coefficient dependence.
        def polynomial(poly):
            result=Yfield.ring()(0)
            for power, coefficient in enumerate(poly.list()):
                if coefficient.numerator().degree()>0 or coefficient.denominator().degree()>0:
                    raise ArithmeticError('sparse actual endpoint moment retains third-index dependence')
                result+=F(coefficient.numerator()[0])/coefficient.denominator()[0]*Y**power
            return result
        return Yfield(polynomial(f.numerator()))/polynomial(f.denominator())
    def endpoint_at_color(f,NN):
        def polynomial(poly):
            result=Yfield(0)
            for powers,c in poly.dict().items():
                a,b,y=powers[:3]
                if any(powers[3:]):
                    raise ArithmeticError('actual endpoint recipe retains third-index dependence')
                result+=Yfield(F(c)*v**a*NN**b)*Y**y
            return result
        return polynomial(f.numerator())/polynomial(f.denominator())
    Enew=endpoint['endpoint44_to_born3_source11'].apply_map(lambda f:endpoint_at_color(f,Nnew)).change_ring(Yfield)
    Elnew=endpoint['endpoint_lower32_to_born3_lower11'].apply_map(lambda f:endpoint_at_color(f,Nnew)).change_ring(Yfield)
    Eunew=endpoint['endpoint_terminal12_to_born3_terminal11'].apply_map(lambda f:endpoint_at_color(f,Nnew)).change_ring(Yfield)
    Bnew=next_chart['retained_basis'].apply_map(scalar_Y).change_ring(Yfield)
    born=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    selected=endpoint['born3_selected_affine_indices']
    born_new={r['indices'][1]:vector(F,[r['state'][i] for i in selected])
              for r in born['actual_source_states'] if r['n']==n+1}
    born_old={r['indices'][1]:vector(F,[r['state'][i] for i in selected])
              for r in born['actual_source_states'] if r['n']==n}
    def atY(f,y):
        def c0(coefficient):
            if coefficient.numerator().degree()>0 or coefficient.denominator().degree()>0:
                raise ArithmeticError('born3 endpoint coefficient retains formal third variable')
            return F(coefficient.numerator()[0])/coefficient.denominator()[0]
        d=sum((c0(c)*y**j for j,c in enumerate(f.denominator().list())),F(0))
        if not d:raise ArithmeticError('actual born3 new box original endpoint guard fails')
        return sum((c0(c)*y**j for j,c in enumerate(f.numerator().list())),F(0))/d
    if args.fold_born3_color:
        def born_coefficient(f,NN):
            def polynomial(poly):
                result=Yfield(0)
                for (a,b,x,y,z),c in poly.dict().items():
                    if x or z or y%2:raise ArithmeticError('born3 color coefficient retains a born/first/unsquared index')
                    result+=Yfield(F(c)*v**a*NN**b)*Y**(y//2)
                return result
            return polynomial(f.numerator())/polynomial(f.denominator())
        born_color=born['readout_transports'][3].apply_map(lambda f:born_coefficient(f,N)).change_ring(Yfield)
        born_index_new=born['readout_transports'][1].apply_map(lambda f:born_coefficient(f,Nnew)).change_ring(Yfield)
        born_lower_color=born_color.apply_map(lambda f:atY(f,F(1))).change_ring(F)
        # Index is evaluated at new color, old endpoint k2=n, so it is strict.
        born_terminal_color=born_index_new.apply_map(lambda f:atY(f,e)).change_ring(F)*born_color.apply_map(lambda f:atY(f,e)).change_ring(F)
        for k2,ss in born_old.items():
            if born_color.apply_map(lambda f:atY(f,v**(2*k2))).change_ring(F)*ss!=born_new[k2]:
                raise ArithmeticError('literal born3 original color source law fails actual box')
        if born_terminal_color*born_old[n]!=born_new[n+1]:
            raise ArithmeticError('genuine diagonal born3 terminal color law fails')
        Eold=endpoint['endpoint44_to_born3_source11'].apply_map(lambda f:endpoint_at_color(f,N)).change_ring(Yfield)
        Elold=endpoint['endpoint_lower32_to_born3_lower11'].apply_map(lambda f:endpoint_at_color(f,N)).change_ring(Yfield)
        Euold=endpoint['endpoint_terminal12_to_born3_terminal11'].apply_map(lambda f:endpoint_at_color(f,N)).change_ring(Yfield)
        Bold=color['old_source_basis'].apply_map(scalar_Y).change_ring(Yfield)
    records=[];resume_count=0;saved_in_child=0
    source_fingerprints=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths]
    prefix_path=OUT/(stem+'_prefix.sobj')
    shard_directory=OUT/(stem+'_shards');manifest_path=shard_directory/'manifest.json'
    manifest=dict(schema='actual.finite.color.atomic.shards.v1',field=str(K),source_artifacts=source_fingerprints,
                  total_rows=len(specs),completed_rows=0,shards=[])
    if args.resume:
        manifest=json.loads(manifest_path.read_text());resume_count=manifest['completed_rows']
        if manifest['field']!=str(K) or resume_count>len(specs):raise ArithmeticError('actual completed shard field or size differs from original chart')
        if manifest['source_artifacts']!=source_fingerprints:
            raise ArithmeticError('original source artifacts changed since completed prefix')
        seen=0
        for shard in manifest['shards']:
            pth=Path(shard['path'])
            if not pth.stat().st_size or hashlib.sha256(pth.read_bytes()).hexdigest()!=shard['sha256']:
                raise ArithmeticError('completed atomic shard is empty or its literal bytes changed')
            if shard['start_row']!=seen:raise ArithmeticError('actual completed atomic shard row range has a gap')
            for summary,spec in zip(shard['rows'],specs[seen:seen+shard['row_count']]):
                if any(summary[key]!=spec[key] for key in ['shape','coordinate','kind']):
                    raise ArithmeticError('actual completed shard source row order changed')
                expected=spec['weight'].dot_product(new_moments[spec['shape']*dim:(spec['shape']+1)*dim])
                if F(summary['actual_next_moment'])!=expected:raise ArithmeticError('actual completed shard source moment changed')
            seen+=shard['row_count']
        if seen!=resume_count:raise ArithmeticError('actual completed atomic shard row count differs from manifest')
        print(json.dumps(dict(phase='actual_color_resume_verified',completed=resume_count,total=len(specs),
                              new_row_budget=args.count,seconds=time.perf_counter()-start)),flush=True)
    elif args.all_color_rows and manifest_path.exists():
        raise ValueError('completed all-row atomic shards exist; preserve them with --resume')
    elif args.all_color_rows and prefix_path.exists() and prefix_path.stat().st_size:
        raise ValueError('legacy prefix exists; migrate it separately before starting atomic shards')
    stop_count=min(len(specs),resume_count+args.count) if args.all_color_rows else len(specs)
    def save_shard(segment,start_row):
        shard_directory.mkdir(exist_ok=True)
        path=shard_directory/('rows_'+str(start_row).zfill(4)+'_'+str(start_row+len(segment)).zfill(4)+'.sobj')
        temporary=shard_directory/'writing.sobj'
        payload=dict(field=K,records=segment,start_row=start_row,source_artifacts=source_fingerprints)
        save(payload,str(temporary));readback=load(str(temporary))
        if readback!=payload:raise ArithmeticError('atomic actual color shard literal save/load readback fails')
        temporary.replace(path)
        metadata=dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),start_row=start_row,
                      row_count=len(segment),exact_literal_save_load_readback=True,
                      rows=[{key:r[key] for key in ['shape','coordinate','kind','actual_next_moment']} for r in segment])
        manifest['shards'].append(metadata);manifest['completed_rows']=start_row+len(segment)
        temporary_json=shard_directory/'writing.json';temporary_json.write_text(json.dumps(manifest,indent=2)+'\n')
        temporary_json.replace(manifest_path)
    for spec in specs[resume_count:stop_count]:
        shape,coordinate,weight=spec['shape'],spec['coordinate'],spec['weight']
        literal=new_shapes[shape]*(weight.change_ring(K)*C)
        coefficients,flux,lower,upper=reduce(literal)
        double_frame_weights=frame_weights(coefficients[5*dim:6*dim])
        future_moment_weights=future_weights(coefficients[7*dim:8*dim]) if args.retain_future_moment else vector(F,0)
        created_factor=at(new_shapes[shape],Nnew**2)
        created_box=vector(Yfield,11);created_lower=vector(Yfield,11);created_terminal=vector(Yfield,11)
        created_box=created_factor*(weight[:130].change_ring(Yfield)*Bnew*Enew)
        created_lower=created_factor*(weight[130:162].change_ring(Yfield)*Elnew)
        created_terminal=created_factor*(weight[162:].change_ring(Yfield)*Eunew)
        actual_created=sum((created_box.apply_map(lambda f:atY(f,v**(2*k2))).change_ring(F).dot_product(ss)
                            for k2,ss in born_new.items()),F(0))
        actual_created+=created_lower.apply_map(lambda f:atY(f,F(1))).change_ring(F).dot_product(born_new[0])
        actual_created+=created_terminal.apply_map(lambda f:atY(f,Nnew**2)).change_ring(F).dot_product(born_new[n+1])
        direct_created=created_factor*weight.dot_product(new_states[n+1])
        if actual_created!=direct_created:
            raise ArithmeticError('true new third top differs from original born3 finite box and faces')
        expected=weight.dot_product(new_moments[shape*dim:(shape+1)*dim])
        predicted=coefficients.dot_product(old_moments)+upper.dot_product(old_states[n])-lower.dot_product(old_states[0])+actual_created
        if expected!=predicted:raise ArithmeticError('actual finite moment color transition with both faces and born3 fails')
        record=dict(shape=shape,coordinate=coordinate,kind=spec['kind'],new_source_weight174=weight,
                    original_old_box_color_row174=literal,
                    original_third_flux174=flux,old_moment_coefficients1044=coefficients,
                    old_double_frame_residue_space_coefficients=double_frame_weights,
                    old_future_pole_source_image_coefficients=future_moment_weights,
                    original_lower174_row=-lower,canonical_upper174_row=upper,
                    actual_new_born3_box11_row=created_box,
                    actual_new_born3_lower11_row=created_lower,
                    actual_new_born3_terminal11_row=created_terminal,
                    new_born3_color_is_not_yet_reduced_to_old_born3=not args.fold_born3_color,
                    actual_next_moment=int(expected),actual_old_moment_contribution=int(coefficients.dot_product(old_moments)),
                    actual_lower_contribution=int(-lower.dot_product(old_states[0])),
                    actual_canonical_upper_contribution=int(upper.dot_product(old_states[n])),
                    actual_new_born3_contribution=int(actual_created),
                    frame_double_moment_coordinates=[i for i in range(dim) if coefficients[5*dim+i]])
        records.append(record)
        if args.fold_born3_color:
            old_box=created_box*born_color+upper[:130].change_ring(Yfield)*Bold*Eold
            old_lower=created_lower.apply_map(lambda f:atY(f,F(1))).change_ring(F)*born_lower_color
            old_lower+=upper[130:162].change_ring(Yfield)*Elold
            new_top=created_box.apply_map(lambda f:atY(f,Nnew**2)).change_ring(F)+created_terminal.apply_map(lambda f:atY(f,Nnew**2)).change_ring(F)
            old_terminal=new_top*born_terminal_color+upper[162:].change_ring(Yfield)*Euold
            old_born_total=sum((old_box.apply_map(lambda f:atY(f,v**(2*k2))).change_ring(F).dot_product(ss)
                               for k2,ss in born_old.items()),F(0))
            old_born_total+=old_lower.apply_map(lambda f:atY(f,F(1))).change_ring(F).dot_product(born_old[0])
            old_born_total+=old_terminal.apply_map(lambda f:atY(f,e)).change_ring(F).dot_product(born_old[n])
            if old_born_total!=upper.dot_product(old_states[n])+actual_created:
                raise ArithmeticError('old and new genuine born3 domains and born23 terminal assembly fails')
            record.update(actual_old_born3_box11_row=old_box,actual_old_born3_lower11_row=old_lower,
                          actual_old_born3_terminal11_row=old_terminal,actual_old_born3_total=int(old_born_total),
                          old_compressed_moment_coefficients=vector(F,list(coefficients[:5*dim])+list(coefficients[6*dim:7*dim])+list(double_frame_weights)+list(future_moment_weights)))
            if record['old_compressed_moment_coefficients'].dot_product(old_compressed)!=coefficients.dot_product(old_moments):
                raise ArithmeticError('actual compressed moments differ from original retained moment contraction')
        completed=resume_count+len(records)
        if len(records)%16==0 or completed==stop_count:
            if args.all_color_rows:
                save_shard(records[saved_in_child:],resume_count+saved_in_child);saved_in_child=len(records)
            else:
                temporary=OUT/(stem+'_prefix_writing.sobj')
                save(dict(field=K,records=records,partial=False,source_artifacts=source_fingerprints),str(temporary));temporary.replace(prefix_path)
        if not args.all_color_rows or len(records)%16==0 or completed==stop_count:print(json.dumps(dict(phase='actual_final_color_moment',completed=completed,shape=shape,coordinate=coordinate,
                              old_nonzero_moments=sum(bool(c) for c in coefficients),
                              new_frame_double_coordinates=len(record['frame_double_moment_coordinates']),
                              finite_identity_value=int(expected),seconds=time.perf_counter()-start)),flush=True)
    report=dict(status='actual_finite_third_moment_color_rows_with_all_faces_replayed',
                n=n,next_n=n+1,v=int(v),N=int(N),prime=int(F.characteristic()),
                original_coupled_source_dimension=dim,old_moment_shape_count=len(shapes),
                double_frame_residue_space_dimension=len(frame_rows),
                future_pole_source_image_dimension=len(future_rows),
                exact_original_color_residue_image_coverage=True,
                next_color_residue_triple_pole_product_zero=bool(args.extra_row),
                retained_old_moment_dimension=(6 if args.retain_zero_moment else 5)*dim+len(frame_rows)+len(future_rows),
                checked_color_rows=resume_count+len(records),exact_original_coefficient_replays=dim*(resume_count+len(records)),
                resumed_previously_completed_rows=resume_count,new_color_rows_this_guard_child=len(records),
                actual_finite_color_row_replays=resume_count+len(records),
                true_new_top_born3_finite_box_and_two_face_replays=resume_count+len(records),
                actual_lower_and_canonical_upper_retained=True,
                original_preproduct_guards_retained_by_source_references=True,
                old_upper174_retains_exact_born3_endpoint_recipe=True,
                born3_new_color_to_old_color_and_born23_not_yet_assembled=not args.fold_born3_color,
                all882_third_moment_color_rows_replayed=args.all_color_rows and resume_count+len(records)==len(specs),
                genuine_simple_zero_moments_retained=args.retain_zero_moment,
                genuine_future_pole_source_image_moments_retained=args.retain_future_moment,
                all_current_third_moment_color_rows_replayed=args.all_color_rows and resume_count+len(records)==len(specs),
                all_born3_color_old_box_and_strict_diagonal_terminal_replayed=bool(args.fold_born3_color),
                born3_old_remaining_index_box_forcing_not_yet_closed=True,
                complete_finite_color_system_derived=False,
                stable_fixed_raw_target_submodule_checked=False,
                initial_value_kernel_certificates_complete=False,
                raw_operator_rows=457100,raw_operator_sha256='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41',
                characteristic_zero=False,no_residual_recurrence_or_annihilation_premise=True,
                ann_all_proved=False,seconds=time.perf_counter()-start,
                source_artifacts=source_fingerprints)
    if args.all_color_rows and resume_count+len(records)<len(specs):
        report.update(status='actual_finite_color_atomic_shards_replayed',partial=True,completed_rows=resume_count+len(records),total_rows=len(specs),
                      atomic_shard_count=len(manifest['shards']),atomic_shard_manifest=str(manifest_path),orderly_guard_child_boundary=True)
        (OUT/(stem+'_prefix.json')).write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps(report),flush=True);return
    if args.all_color_rows and vector(F,[F(summary['actual_next_moment']) for shard in manifest['shards'] for summary in shard['rows']])!=new_compressed:
        raise ArithmeticError('all actual new moments differ from original compressed source row order')
    save(dict(field=K,shapes=shapes,new_shapes=new_shapes,old_moments1044=old_moments,
              old_compressed_moments=old_compressed,new_compressed_moments=new_compressed,
              frame_residue_rows=frame_rows,frame_old=frame_old,frame_new=frame_new,
              future_pole_source_rows=future_rows,future_old=future_old,future_new=future_new,
              new_moments1044=new_moments,report=report,
              **(dict(record_shards=manifest['shards'],atomic_shard_manifest=str(manifest_path),records_last_guard_child=records)
                  if args.all_color_rows else dict(records=records)),
              **(dict(born_color11=born_color,born_lower_color11=born_lower_color,
                      born_strict_diagonal_terminal_color11=born_terminal_color) if args.fold_born3_color else {})),
         str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
