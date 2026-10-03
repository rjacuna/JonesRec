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
    args = ap.parse_args(); start = time.perf_counter()
    specifications = [tuple(map(int, s.split(':'))) for s in args.spec] if args.spec else [
        (0,0), (0,130), (0,162), (0,173), (4,0)]
    if len(specifications)+len(args.extra_row or [])>8 or any(not 0<=s<6 or not 0<=i<174 for s,i in specifications):
        raise ValueError('bounded pilot accepts at most eight shape/source rows')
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
            if f != sum((K(c)*h for c,h in zip(cs,shapes)),K(0)):
                raise ArithmeticError('actual color source has an unretained pole family')
            grouped.append(cs)
        return vector(F,[cs[j] for j in range(6) for cs in grouped])
    def reconstruct(cs):
        return vector(K,[sum((K(cs[j*dim+i])*h for j,h in enumerate(shapes)),K(0))
                         for i in range(dim)])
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
    if args.extra_row:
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
        if any(not 0<=i<len(frame_rows) for i in args.extra_row):raise ValueError('extra frame row out of range')
    specs=[dict(shape=shape,coordinate=coordinate,weight=vector(F,[int(j==coordinate) for j in range(dim)]),kind='original_moment')
           for shape,coordinate in specifications]
    specs += [dict(shape=5,coordinate=i,weight=frame_new.row(i),kind='double_frame_residue_moment')
              for i in args.extra_row or []]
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
    def endpoint_new(f):
        def polynomial(poly):
            result=Yfield(0)
            for powers,c in poly.dict().items():
                a,b,y=powers[:3]
                if any(powers[3:]):
                    raise ArithmeticError('actual endpoint recipe retains third-index dependence')
                result+=Yfield(F(c)*v**a*Nnew**b)*Y**y
            return result
        return polynomial(f.numerator())/polynomial(f.denominator())
    Enew=endpoint['endpoint44_to_born3_source11'].apply_map(endpoint_new).change_ring(Yfield)
    Elnew=endpoint['endpoint_lower32_to_born3_lower11'].apply_map(endpoint_new).change_ring(Yfield)
    Eunew=endpoint['endpoint_terminal12_to_born3_terminal11'].apply_map(endpoint_new).change_ring(Yfield)
    Bnew=next_chart['retained_basis'].apply_map(scalar_Y).change_ring(Yfield)
    born=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    selected=endpoint['born3_selected_affine_indices']
    born_new={r['indices'][1]:vector(F,[r['state'][i] for i in selected])
              for r in born['actual_source_states'] if r['n']==n+1}
    def atY(f,y):
        def c0(coefficient):
            if coefficient.numerator().degree()>0 or coefficient.denominator().degree()>0:
                raise ArithmeticError('born3 endpoint coefficient retains formal third variable')
            return F(coefficient.numerator()[0])/coefficient.denominator()[0]
        d=sum((c0(c)*y**j for j,c in enumerate(f.denominator().list())),F(0))
        if not d:raise ArithmeticError('actual born3 new box original endpoint guard fails')
        return sum((c0(c)*y**j for j,c in enumerate(f.numerator().list())),F(0))/d
    records=[]
    for spec in specs:
        shape,coordinate,weight=spec['shape'],spec['coordinate'],spec['weight']
        literal=new_shapes[shape]*(weight.change_ring(K)*C)
        coefficients,flux,lower,upper=reduce(literal)
        double_frame_weights=frame_weights(coefficients[5*dim:6*dim])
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
                    original_lower174_row=-lower,canonical_upper174_row=upper,
                    actual_new_born3_box11_row=created_box,
                    actual_new_born3_lower11_row=created_lower,
                    actual_new_born3_terminal11_row=created_terminal,
                    new_born3_color_is_not_yet_reduced_to_old_born3=True,
                    actual_next_moment=int(expected),actual_old_moment_contribution=int(coefficients.dot_product(old_moments)),
                    actual_lower_contribution=int(-lower.dot_product(old_states[0])),
                    actual_canonical_upper_contribution=int(upper.dot_product(old_states[n])),
                    actual_new_born3_contribution=int(actual_created),
                    frame_double_moment_coordinates=[i for i in range(dim) if coefficients[5*dim+i]])
        records.append(record)
        save(dict(field=K,records=records,partial=len(records)<len(specs)),
             str(OUT/'actual_integrated_final_color_moment_pilot_n2_prefix.sobj'))
        print(json.dumps(dict(phase='actual_final_color_moment',shape=shape,coordinate=coordinate,
                              old_nonzero_moments=sum(bool(c) for c in coefficients),
                              new_frame_double_coordinates=len(record['frame_double_moment_coordinates']),
                              finite_identity_value=int(expected),seconds=time.perf_counter()-start)),flush=True)
    report=dict(status='actual_finite_third_moment_color_rows_with_all_faces_replayed',
                n=n,next_n=n+1,v=int(v),N=int(N),prime=int(F.characteristic()),
                original_coupled_source_dimension=dim,old_moment_shape_count=6,
                double_frame_residue_space_dimension=len(frame_rows),
                exact_original_color_residue_image_coverage=True,
                next_color_residue_triple_pole_product_zero=bool(args.extra_row),
                retained_old_moment_dimension=5*dim+len(frame_rows),
                checked_color_rows=len(records),exact_original_coefficient_replays=dim*len(records),
                actual_finite_color_row_replays=len(records),
                true_new_top_born3_finite_box_and_two_face_replays=len(records),
                actual_lower_and_canonical_upper_retained=True,
                original_preproduct_guards_retained_by_source_references=True,
                old_upper174_retains_exact_born3_endpoint_recipe=True,
                born3_new_color_to_old_color_and_born23_not_yet_assembled=True,
                complete_finite_color_system_derived=False,
                stable_fixed_raw_target_submodule_checked=False,
                initial_value_kernel_certificates_complete=False,
                raw_operator_rows=457100,raw_operator_sha256='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41',
                characteristic_zero=False,no_residual_recurrence_or_annihilation_premise=True,
                ann_all_proved=False,seconds=time.perf_counter()-start,
                source_artifacts=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths])
    save(dict(field=K,shapes=shapes,new_shapes=new_shapes,old_moments1044=old_moments,
              frame_residue_rows=frame_rows,frame_old=frame_old,frame_new=frame_new,
              new_moments1044=new_moments,records=records,report=report),
         str(OUT/'actual_integrated_final_color_moment_pilot_n2.sobj'))
    (OUT/'actual_integrated_final_color_moment_pilot_n2.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
