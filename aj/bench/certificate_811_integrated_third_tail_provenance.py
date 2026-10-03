"""Compact original source44 strict third law, before any quotient reduction.

The literal 44 matrix is eleven identical weighted four-state tails. This
export binds the original fractions to node/leaf factors and preserves the
source row map and original denominator guards for the actual Lean source.
"""
import hashlib
import json
import sys
import time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj'), str(ROOT/'aj/bench')]
from sage.all import QQ, PolynomialRing, load, matrix
from certificate_811_local import OUT


def main():
    start = time.perf_counter()
    paths = [OUT/'actual_integrated_affine56_constraint.sobj',
             OUT/'actual_integrated_first_affine56.sobj',
             OUT/'network_flat_state.sobj',
             OUT/'actual_integrated_third_source_char0.sobj']
    first, original, net, third = [load(str(p)) for p in paths]
    K = first['elimination_embedding'].base_ring(); v, N, Y, Z = map(K, K.ring().gens())
    keep = list(range(40))+list(range(48,52))
    M = first['reduced_transports'][2].matrix_from_rows_and_columns(keep, keep)
    tail = M[:4,:4]
    if M != matrix.identity(K,11).tensor_product(tail):
        raise ArithmeticError('literal original source44 is not I11 tensor strict tail')
    P = PolynomialRing(QQ, names=('v','N','V2','V3')); L = P.fraction_field()
    vv, nn, V2, V3 = map(L, P.gens())
    def rooted(f):
        def pol(p):
            return sum((L(c)*vv**a*nn**b*V2**(2*y)*V3**(2*z)
                        for (a,b,y,z), c in p.dict().items()), L(0))
        return pol(f.numerator())/pol(f.denominator())
    def network(f):
        def pol(p):
            if any(e[2] for e in p.dict()):
                raise ArithmeticError('strict third tail retains first-index dependence')
            return sum((L(c)*vv**a*nn**b*V2**y*V3**z
                        for (a,b,x,y,z),c in p.dict().items()), L(0))
        return pol(f.numerator())/pol(f.denominator())
    node = net['vertex_transports'][2][1].apply_map(network).change_ring(L)
    leaf = net['vertex_transports'][3][0].apply_map(network).change_ring(L)
    gauge = network(net['scalar_index_ratios'][2])
    actual_tail = tail.apply_map(rooted).change_ring(L)
    if actual_tail != gauge*node.tensor_product(leaf):
        raise ArithmeticError('original strict third source tail differs from weighted node/leaf')
    # The generic source producer stores exactly this original third44 row
    # with X2 as the outer variable; verify every coefficient independently.
    chart = third['original_third44_connection']; CY = chart.base_ring().ring().gen()
    def nested(f):
        def pol(p):
            out = chart.base_ring().ring()(0)
            for (a,b,y,z),c in p.dict().items():
                out += QQ(c)*third['field'].gens()[0]**a*third['field'].gens()[1]**b*CY**y*third['field'].gens()[2]**z
            return out
        return chart.base_ring()(pol(f.numerator()))/pol(f.denominator())
    if M.apply_map(nested).change_ring(chart.base_ring()) != chart:
        raise ArithmeticError('compact original source44 differs from retained char0 source rows')
    def polynomial(p):
        return [[list(map(int,e)), str(c.numerator()), str(c.denominator())]
                for e,c in sorted(p.dict().items())]
    def fraction(f):
        return dict(numerator=polynomial(f.numerator()), denominator=polynomial(f.denominator()))
    def factor_recipe(p):
        decomposition = p.factor(); rebuilt = p.parent()(decomposition.unit()); factors = []
        for a, power in decomposition:
            rebuilt *= a**power
            factors.append(dict(polynomial=polynomial(a), multiplicity=int(power)))
        if rebuilt != p: raise ArithmeticError('original strict tail factor product fails')
        unit = decomposition.unit()
        return dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),
                    factors=factors,exact_literal_polynomial_product_checked=True)
    def sparse(A):
        return [dict(row=i,column=j,value=fraction(A[i,j]),
                     numerator_factor_recipe=factor_recipe(A[i,j].numerator()),
                     denominator_factor_recipe=factor_recipe(A[i,j].denominator()))
                for i in range(A.nrows()) for j in range(A.ncols()) if A[i,j]]
    guards = []
    for owner, A in [('original_square_tail4',tail),('nodeKExpanded',node),
                     ('leafKExpanded',leaf),('weighted_rooted_tail4',actual_tail)]:
        for entry in sparse(A):
            guards.append(dict(owner=owner,row=entry['row'],column=entry['column'],
                               denominator=entry['value']['denominator']))
    guards.append(dict(owner='original_scalar_index_ratio3',denominator=fraction(gauge)['denominator']))
    records = dict(schema='actual.third.strict.original.source44.tail.v1',
                   source_artifacts=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest())
                                     for p in paths],
                   square_variables=list(map(str,K.ring().gens())),
                   rooted_variables=list(map(str,P.gens())),
                   original_reduced52_row_selectors=keep,
                   source44_row_map=[dict(row=i,original_reduced52_row=keep[i],
                                         original_affine56_row=i if i<40 else i+12,
                                         incident_group=i//4,tail_coordinate=i%4,
                                         actual_source_kind='finite_first_volume' if i<40 else 'genuine_born_first_child')
                                     for i in range(44)],
                   original_square_tail4_sparse=sparse(tail),
                   original_rooted_tail4_sparse=sparse(actual_tail),
                   original_nodeKExpanded_sparse=sparse(node),
                   original_leafKExpanded_sparse=sparse(leaf),
                   original_scalar_index_ratio3=fraction(gauge),
                   original_scalar_index_ratio3_numerator_factors=factor_recipe(gauge.numerator()),
                   original_scalar_index_ratio3_denominator_factors=factor_recipe(gauge.denominator()),
                   original_denominator_guards=guards,
                   exact_I11_tensor_tail4_coordinate_replays=44*44,
                   exact_node_leaf_weighted_tail_coordinate_replays=16,
                   exact_char0_source44_original_coefficient_replays=44*44,
                   strict_actual_scope='all k2<=n and k3<n; original preproducts remain required',
                   source_identity='source44(n,k2,k3+1)=(I11 tensor weightedTail4)*source44(n,k2,k3)',
                   weighted_tail_recipe='indexRatio3*nodeKExpanded(true,v,N,V3,V2) tensor leafKExpanded(false,v,N,V3)',
                   canonical_singular_endpoint_extension_not_inferred=True,
                   no_quotient_or_annihilation_premise=True,
                   characteristic_zero=True,kernel_source_binding_complete=False,
                   ann_all_proved=False,seconds=time.perf_counter()-start)
    out = OUT/'actual_integrated_third_original_tail4_provenance.json'
    out.write_text(json.dumps(records,indent=2)+'\n')
    print(json.dumps(dict(path=str(out),sha256=hashlib.sha256(out.read_bytes()).hexdigest(),
                          bytes=out.stat().st_size,nonzero_tail_entries=len(sparse(tail)),
                          seconds=records['seconds'])),flush=True)


if __name__ == '__main__': main()
