"""Exact selected original born23 flux factors, including terminal guards.

Read the immutable original source fractions, substitute X2=1 in their
numerators and denominators separately, and retain every preproduct guard.
The shifted flux is factored before evaluating the singular k1=n face.
No all-index source theorem follows merely from this coefficient export.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import QQ, PolynomialRing, matrix, vector
from certificate_811_local import OUT


def main():
    start = time.perf_counter()
    source = OUT / 'fullincident_boundary13_source_bindings.json'
    data = json.loads(source.read_text())
    P = PolynomialRing(QQ, names=data['variables'])
    K = P.fraction_field()
    v, N, X, Y, Z = map(K, P.gens())

    def decode(xs):
        return P({tuple(e): QQ(a) / QQ(b) for e, a, b in xs})

    def encoded(p):
        return [[list(map(int, e)), str(c.numerator()), str(c.denominator())]
                for e, c in sorted(p.dict().items())]

    def factors(p):
        if not p:
            return dict(unit='0', factors=[])
        f = p.factor()
        if P(f) != p:
            raise ArithmeticError('polynomial factor reconstruction failed')
        return dict(unit=str(f.unit()),
                    factors=[dict(polynomial=encoded(a), expression=str(a),
                                  multiplicity=int(m)) for a, m in f])

    def pol(p):
        return dict(terms=encoded(p), expression=str(p), factorization=factors(p))

    def fraction(f):
        f = K(f)
        return dict(numerator=pol(f.numerator()), denominator=pol(f.denominator()),
                    expression=str(f))

    def factored_expression(f):
        return str(f.factor()) if f else '0'

    def specialize_pol(p, x=X):
        return P(p(v, N, x, K(1), Z))

    def literal(entry):
        # These pairs remain separate even when specialization creates a gcd.
        pn, pd = decode(entry['numerator']), decode(entry['denominator'])
        n, d = specialize_pol(pn), specialize_pol(pd)
        if not d:
            raise ArithmeticError('original preproduct denominator is identically zero')
        return dict(original=entry, specialized_numerator=pol(n),
                    specialized_denominator=pol(d),
                    rational=fraction(K(n) / d)), K(n) / d, (n, d)

    def eval_at(f, x):
        n, d = specialize_pol(f.numerator(), x), specialize_pol(f.denominator(), x)
        if not d:
            raise ArithmeticError('guarded row has an identically singular endpoint')
        return K(n) / d

    # qn(k+1)^2*qn(n-k)*qn(n+k+2), with X=v^(2k).
    dn = (v**2*X-1)**2*(N**2-X)*(v**4*N**2*X-1)
    dd = N**2*X**2*(v**2-1)**4
    D = dn/dd
    # The lower selected source coordinate1 divided by coordinate0. The
    # positive source at k=0 is v^(2n^2+4n), with the same negative top.
    lower_top_ratio = v**2*(v**6*N**4-1)/(v**2-1)
    child_multiplier = -(v**2*N**2-1)**2*(v**4*N**4-1)/(v*N**4*(v**2-1)**3)
    A=v**2*N**2-X; B=v**4*N**2-X; C=v**6*N**4-1
    E=v**10*N**4-1; T=v**4*N**2-1; S=v**2-1
    R=v**2*X-1; H=v**4*N**2*X-1; J=v**6*N**2-1
    Q=v**2*N**2-1
    Q8=v**8*N**4+v**4*N**2-v**2*N**2-1
    Q11=2*v**14*N**6-v**12*N**6+v**10*N**4-2*v**8*N**4-2*v**6*N**2+v**2*N**2+1
    square_weights=dict(const=(-v**10*N**4+2*v**6*N**2-v**4)/(Q*T**2),
                        self=(v**8*N**4-3*v**4*N**2+2*v**2)/(Q*T),
                        lower=-v**10*N**2*C/(S*T**2),
                        child=v**9*N**4*S/(Q*T**2))
    compact_lower={15:Q**2*E/(v**6*N**4*S**2*T),
                   21:Q**2*E**2*Q8/(v**2*N**2*S**3*C*T),
                   24:Q**2*E**2*Q11/(N**2*S**3*J**2*C*T)}
    compact_square={15:-Q**2*E*T/(v**16*N**6*S*C),
                    21:-Q**2*E**2*Q8*T/(v**12*N**4*S**2*C**2),
                    24:-Q**2*E**2*Q11*T/(v**10*N**4*S**2*J**2*C**2)}
    lower_recipes={15:'Q^2*E/(v^6*N^4*S^2*T)',
                   21:'Q^2*E^2*Q8/(v^2*N^2*S^3*C*T)',
                   24:'Q^2*E^2*Q11/(N^2*S^3*J^2*C*T)'}
    square_recipes={15:'-Q^2*E*T/(v^16*N^6*S*C)',
                    21:'-Q^2*E^2*Q8*T/(v^12*N^4*S^2*C^2)',
                    24:'-Q^2*E^2*Q11*T/(v^10*N^4*S^2*J^2*C^2)'}
    # Actual selected source0/source1 at k1=n follows from the positive
    # channel single-term formula; this is not a free-state row identity.
    terminal_source_ratio=S/(v**2*N**2*C)
    P8=-v**12*N**6+v**6*N**4*X+2*v**4*N**2-v**2*N**2-X
    P11=(-2*v**18*N**8+v**16*N**8+v**14*N**6*X+v**12*N**6
         +3*v**10*N**4-2*v**8*N**4-v**6*N**4*X-2*v**6*N**2*X
         +v**4*N**2*X-2*v**4*N**2+v**2*N**2+X)
    P8s=-v**10*N**6+v**6*N**4*X+2*v**2*N**2-N**2-X
    P11s=(-2*v**16*N**8+v**14*N**8+v**14*N**6*X+v**10*N**6
          +3*v**8*N**4-v**6*N**4*X-2*v**6*N**4-2*v**6*N**2*X
          +v**4*N**2*X-2*v**2*N**2+N**2+X)
    compact_b={
        15:[(X-1)*A*E/(v**6*N**2*T*C*B),-A**2*E/(v**8*N**4*S*C*B)],
        21:[K(0),A**2*E**2*P8/(v**4*N**2*S**2*C**2*B**2)],
        24:[K(0),A**2*E**2*P11/(v**2*N**2*S**2*J**2*C**2*B**2)]}
    compact_c={
        15:[X**2*S**4*E/(v**6*T*C*A*R*H),-X**2*S**3*(N**2-X)*E/(v**6*N**2*C*A*R**2*H)],
        21:[K(0),X**2*S**2*(N**2-X)*E**2*P8s/(v**2*R**2*H*C**2*A**2)],
        24:[K(0),X**2*S**2*(N**2-X)*E**2*P11s/(R**2*H*J**2*C**2*A**2)]}
    recipes={
        15:dict(b=['(X1-1)*A*E/(v^6*N^2*T*C*B)','-A^2*E/(v^8*N^4*S*C*B)'],
                c=['X1^2*S^4*E/(v^6*T*C*A*R*H)','-X1^2*S^3*(N^2-X1)*E/(v^6*N^2*C*A*R^2*H)']),
        21:dict(b=['0','A^2*E^2*P8/(v^4*N^2*S^2*C^2*B^2)'],
                c=['0','X1^2*S^2*(N^2-X1)*E^2*P8s/(v^2*R^2*H*C^2*A^2)']),
        24:dict(b=['0','A^2*E^2*P11/(v^2*N^2*S^2*J^2*C^2*B^2)'],
                c=['0','X1^2*S^2*(N^2-X1)*E^2*P11s/(R^2*H*J^2*C^2*A^2)'])}

    connection = matrix(K, [[literal(f)[1] for f in row]
                            for row in data['incident_connection4x4']])
    selected_connection = connection.matrix_from_rows_and_columns([1, 3], [1, 3])
    # This is the unweighted selected actual index matrix. Its entries stay
    # regular at the endpoint; the singular original weighted matrix does not.
    cleared_connection=-D*selected_connection
    cleared_terminal=cleared_connection.apply_map(lambda f:eval_at(f,N**2))
    rows = []
    for record_index in [15, 21, 24]:
        original = data['records'][record_index]
        if original['direction'] != 3 or original['basis_index'] != record_index-13:
            raise ArithmeticError('original record provenance changed')
        b, bs, literal_b, literal_bs, raw_bs = [], [], [], [], []
        for j in [1, 3]:
            lb, f, _ = literal(original['flux_vector4'][j])
            ls, fs, pair = literal(original['shifted_flux_row4'][j])
            literal_b.append(lb); literal_bs.append(ls)
            b.append(f); bs.append(fs); raw_bs.append(pair)
            shifted = K(f.numerator()(v, N, v**2*X, K(1), Z)) / f.denominator()(v, N, v**2*X, K(1), Z)
            if fs != shifted:
                raise ArithmeticError('separate literal shifted flux does not reconstruct')
        c = [f/D for f in bs]
        if b != compact_b[record_index] or c != compact_c[record_index]:
            raise ArithmeticError('named compact factors do not match original fractions')
        coefficients=[literal(f)[1] for f in original['coefficient_vector13']]
        support=[i for i,f in enumerate(coefficients) if f]
        if set(support)-{2,8,11,12}:
            raise ArithmeticError('selected original coefficient support changed')
        exact_cleared = []
        for (sn, sd), f in zip(raw_bs, c):
            left = P(sn*dd*f.denominator())
            right = P(sd*dn*f.numerator())
            if left != right:
                raise ArithmeticError('literal shifted bs=D*c cross product failed')
            if specialize_pol(sn, N**2) != 0:
                raise ArithmeticError('literal shifted numerator lacks the terminal zero')
            exact_cleared.append(dict(identity='bs_numerator*D_denominator*c_denominator=bs_denominator*D_numerator*c_numerator',
                                      left_sha256=hashlib.sha256(json.dumps(encoded(left)).encode()).hexdigest(),
                                      right_sha256=hashlib.sha256(json.dumps(encoded(right)).encode()).hexdigest(),
                                      characteristic_zero_checked=True))
        b0 = [eval_at(f, K(1)) for f in b]
        ce = [eval_at(f, N**2) for f in c]
        be = [eval_at(f, N**2) for f in b]
        canonical = vector(K, bs)*selected_connection
        terminal = [eval_at(f, N**2) for f in canonical]
        expected_terminal=-vector(K,ce)*cleared_terminal
        if list(expected_terminal)!=terminal:
            raise ArithmeticError('canonical terminal row differs from regular cleared row')
        actual_terminal_contraction=terminal[0]*terminal_source_ratio+terminal[1]
        if actual_terminal_contraction:
            raise ArithmeticError('canonical terminal row fails actual single-term source ratio')
        negative_lower=-b0[0]-lower_top_ratio*b0[1]
        if negative_lower!=compact_lower[record_index] or coefficients[12]!=compact_square[record_index]:
            raise ArithmeticError('named lower/square factors differ from original fractions')
        if negative_lower-coefficients[12]*square_weights['lower']:
            raise ArithmeticError('actual square-reduced outgoing lower coefficient is nonzero')
        if any(eval_at(f, N**2) for f in bs):
            raise ArithmeticError('literal shifted row does not vanish at the terminal')
        all_guards = []
        for group, guards in original['original_denominator_guards'].items():
            for j, g in enumerate(guards):
                gd = specialize_pol(decode(g))
                if not gd:
                    raise ArithmeticError('original guard identically vanishes on X2=1')
                all_guards.append(dict(group=group, coordinate=j, original=g,
                                       specialized=pol(gd)))
        for j, lb in enumerate(literal_bs):
            all_guards.append(dict(group='shifted_flux', coordinate=j,
                                   original=original['shifted_flux_row4'][[1,3][j]]['denominator'],
                                   specialized=lb['specialized_denominator']))
        rows.append(dict(original_record_index=record_index,
                         original_direction=3, original_basis_index=original['basis_index'],
                         selected_original_columns=[1,3],
                         compact_factor_recipes=recipes[record_index],
                         original_coefficient_support=support,
                         original_selected_coefficients={str(j):literal(original['coefficient_vector13'][j])[0]
                                                         for j in support},
                         compact_negative_lower_recipe=lower_recipes[record_index],
                         compact_original_square_coefficient_recipe=square_recipes[record_index],
                         original_square_coefficient=fraction(coefficients[12]),
                         square_reduced_old_source_coefficients3=[fraction(coefficients[2]),
                                                                 fraction(coefficients[8]-coefficients[12]*square_weights['const']),
                                                                 fraction(coefficients[11]-coefficients[12]*square_weights['self'])],
                         square_reduced_child_correction=fraction(-coefficients[12]*square_weights['child']),
                         outgoing_lower_after_actual_square_characteristic_zero_zero=True,
                         original_flux_vector2=literal_b,
                         original_shifted_flux_vector2=literal_bs,
                         divided_shifted_flux_vector2=[fraction(f) for f in c],
                         literal_factor_cross_products=exact_cleared,
                         lower_flux_vector2=[fraction(f) for f in b0],
                         negative_lower_scalar_relative_weighted_zero=fraction(-b0[0]-lower_top_ratio*b0[1]),
                         terminal_unshifted_flux_vector2=[fraction(f) for f in be],
                         terminal_divided_flux_vector2=[fraction(f) for f in ce],
                         canonical_terminal_row2=[fraction(f) for f in terminal],
                         canonical_terminal_actual_source_contraction_characteristic_zero_zero=True,
                         actual_face_child_scalar=fraction(child_multiplier*ce[1]),
                         actual_face_child_scalar_characteristic_zero_zero=not ce[1],
                         original_preproduct_guard_denominators=all_guards,
                         terminal_divided_denominators=[pol(specialize_pol(f.denominator(),N**2)) for f in c],
                         all_guarded_coefficient_algebra_characteristic_zero_checked=True))
        print(json.dumps(dict(record=record_index, basis=original['basis_index'],
                              b=[factored_expression(f) for f in b],
                              c=[factored_expression(f) for f in c],
                              lower=factored_expression(-b0[0]-lower_top_ratio*b0[1]),
                              child=factored_expression(child_multiplier*ce[1]))),flush=True)
    result = dict(schema='actual.integrated.born23.original.flux.factors.v1',
                  original_source_path=str(source),
                  original_source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                  variables=data['variables'], specialization='X2=1; X1 retained until after bs=D*c reconstruction',
                  D=fraction(D), lower_positive_top_over_source=fraction(lower_top_ratio),
                  compact_named_factors={name:pol(P(f)) for name,f in
                                         [('A',A),('B',B),('C',C),('E',E),('T',T),('S',S),
                                          ('R',R),('H',H),('J',J),('P8',P8),('P11',P11),
                                          ('P8s',P8s),('P11s',P11s),('Q',Q),('Q8',Q8),('Q11',Q11)]},
                  actual_square_source_weights={name:fraction(f) for name,f in square_weights.items()},
                  actual_square_source_weight_recipe='gConst=const; gSelf=self; forcedLowerCoefficient=lower; literalBirth=child',
                  actual_terminal_selected_source_zero_over_one=fraction(terminal_source_ratio),
                  cleared_selected_incident_connection2=[[fraction(f) for f in row]
                                                        for row in cleared_connection.rows()],
                  cleared_selected_incident_terminal2=[[fraction(f) for f in row]
                                                      for row in cleared_terminal.rows()],
                  actual_face_child_multiplier=fraction(child_multiplier), records=rows,
                  source_recipe='weighted(n,k)=born23Outside(n)*H(n,k)*[positiveSource(n,k)*negativeTop(n,k),positiveTop(n,k)*negativeTop(n,k)]',
                  lower_recipe='-b(1) dot weighted(n,0); scalar displayed relative to weighted(n,0)[0]',
                  terminal_recipe='canonical terminal row is (bs*originalIncidentConnection)(X1=N²); evaluate the rational product only',
                  child_recipe='-qn(n+1)^2*qn(2n+2)*c(X1=N²)[1] times the actual retained all-three-born child',
                  face_identity='bs=D*c is reconstructed in QQ before substitution X1=N²; D is zero at the face, never divided there',
                  original_preproduct_guards_retained=True,
                  source_kernel_binding_complete=False, ann_all_proved=False,
                  seconds=time.perf_counter()-start)
    path = OUT/'actual_integrated_born23_flux_factors.json'
    path.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,
                          sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                          seconds=result['seconds'])),flush=True)


if __name__ == '__main__':
    main()
