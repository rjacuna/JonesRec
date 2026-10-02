"""Extract exact Ahat bounds and the constructive Jones presentation.

No samples determine a recurrence budget. This report distinguishes computed
candidate bounds from the source budget, whose formal definition comes from
JonesQuantitativeBudget.sourceBudget. A numerical cutoff is not fabricated
until that source-budget expression has been evaluated or soundly majorized.
"""
import argparse
import hashlib
import json
from pathlib import Path


def operator_metrics(operator, indexing='skein_n'):
    """Exact coefficient heights after q=A^-4, for polynomial-Q operators.

    Stored Ahat acts on F(n)=J(n+1). The pretty-printer's color-N convention
    instead sends q^e*x^j to q^(e-j)*Q^j. Account for that change explicitly.
    """
    if indexing not in ('skein_n', 'color_N'):
        raise ValueError('unknown indexing convention')
    groups = {}
    rows = []
    for (b,j,e),c in operator.items():
        if any(type(a) is not int for a in (b,j,e,c)) or b < 0 or j < 0:
            raise ValueError('integer sparse polynomial-Q operator required')
        if not c:
            continue
        e = e-j if indexing == 'color_N' else e
        groups.setdefault((b,j), {})[e] = c
        rows.append([b,j,e,c])
    if not rows:
        raise ValueError('nonzero candidate required')
    blocks = []
    for (b,j),coeff in sorted(groups.items()):
        lo,hi = min(coeff),max(coeff)
        denominator = max(0,4*hi)
        numerator = denominator-4*lo
        blocks.append(dict(E_order=b,Q_degree=j,q_min=lo,q_max=hi,
                           A_numerator_degree=numerator,A_denominator_degree=denominator,
                           A_height=max(numerator,denominator)))
    height = max(x['A_height'] for x in blocks)
    return dict(indexing=indexing,action='Q F(n)=q^n F(n); q=A^-4',
                E_order=max(row[0] for row in rows),
                coefficient_slots=1+max(row[0] for row in rows),
                Q_degree=max(row[1] for row in rows),A_height=height,
                q_support=[min(row[2] for row in rows),max(row[2] for row in rows)],
                terms=len(rows),coefficient_blocks=len(blocks),
                height_witnesses=[x for x in blocks if x['A_height']==height],
                coefficient_sha256=hashlib.sha256(json.dumps(sorted(rows),separators=(',',':')).encode()).hexdigest())


def normalize_q_height(operator):
    """Optimal global q-monomial scaling for the maximum A coefficient height.

    Each block height / 4 is max(block span, block max-s, s-block min).
    Taking the maximum reduces to max(max span, global max-s,s-global min),
    minimized at an integer midpoint. Scaling by q^-s preserves annihilation.
    """
    exponents=[e for (b,j,e),c in operator.items() if c]
    if not exponents:
        raise ValueError('nonzero candidate required')
    shift=(min(exponents)+max(exponents))//2
    return shift,{(b,j,e-shift):c for (b,j,e),c in operator.items() if c}


def main(argv=None):
    from pretty import load
    from qholo import load_J,knot_word
    import modjones
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('knot')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args(argv)
    op,_=load(args.knot,'A')
    shift,normalized=normalize_q_height(op)
    J,meta=load_J(args.knot)
    word,strands,route,extra=knot_word(args.knot,meta)
    source=dict(word=word,strands=strands,route=route,extra=extra,honest_values=len(J))
    if route in ('plat','plat2b'):
        if strands%2:
            raise ValueError('plat strand count must be even')
        b=strands//2
        std=[[2*i+1,2*i+2] for i in range(b)]
        bottom,top=extra.get('bottom',std),extra.get('top',std)
        r=4*b+1+4*len(word)
        writhe=int(modjones.plat_writhe_general(word,bottom,top,strands))
        sa=int(modjones.plat_sA(word,bottom,top,strands))
        sb=int(modjones.plat_sB(word,bottom,top,strands))
        source.update(bridges=b,bottom=bottom,top=top,internal_coordinates=r,
                      color_residues=4,internal_residue_classes=4**r,
                      factorial_base='A^2',factorial_base_power=8,
                      Jones_base='A^-4',base_A_height=4,
                      source_budget_expression='JonesQuantitativeBudget.sourceBudget P',
                      support=dict(writhe=writhe,sA=sa,sB=sb,crossings=len(word),
                          A_center='n*(sA-sB)-writhe*(n^2+2*n)',
                          A_halfwidth='crossings*n^2+n*(sA+sB-2)'))
    result=dict(knot=args.knot,source=source,
                candidate=operator_metrics(op),color_N_candidate=operator_metrics(op,'color_N'),
                normalized_candidate=dict(q_scalar_exponent=-shift,
                    membership_equivalent='q is nonzero; scalar q^-shift is independent of n',
                    **operator_metrics(normalized)),
                formal_candidate_order_budget=operator_metrics(op)['coefficient_slots'],
                cutoff_formula='max(residual_onset,residual_height//2+1)+residual_order',
                normalized_cutoff_expression=('JonesBudget89.normalizedAhatCutoff'
                    if args.knot=='8_9' else 'budgetCutoff(sourceBudget.applyOperator(4,E_order,Q_degree,A_height))'),
                numerical_source_budget=None,numerical_cutoff=None,
                status='presentation_and_candidate_extracted; source_budget_not_numerically_evaluated',
                premise='exact constructive Jones presentation; no guessed reference recurrence')
    if args.knot == '8_9':
        result.update(current_cutoff_lower_bound=696341272098026404630757376,
                      lower_bound_theorem='BudgetCost89.ahat_cutoff_floor',
                      lower_bound_is_sufficient_cutoff=False)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
    return result


if __name__=='__main__':
    main()
