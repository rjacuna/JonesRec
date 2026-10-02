"""Extract the 8_9 Hhat cutoff inputs without guessing a source budget.

Reports exact candidate metrics and verifies finite honest windows when asked.
Neither empirical growth envelopes nor passing samples establish AnnAll.
"""
import argparse
import json
from pathlib import Path
from ahat_budget import operator_metrics, normalize_q_height
from pretty import load


def main(argv=None):
    from qholo import load_J, knot_word, habiro_C_exact
    from qhsolve import annihilates_exactly
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('knot')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--check-windows', action='store_true')
    args = parser.parse_args(argv)
    op, _ = load(args.knot, 'C')
    shift, normalized = normalize_q_height(op)
    J, meta = load_J(args.knot)
    word, strands, route, extra = knot_word(args.knot, meta)
    source = dict(word=word, strands=strands, route=route, extra=extra,
                  honest_J_values=len(J), sequence='C(k)', indexing='Q C(k)=q^k C(k)',
                  source_budget_expression='CyclotomicQuantitativeBudget.sourceBudget P')
    if route in ('plat', 'plat2b'):
        source.update(bridges=strands//2, internal_coordinates=4*(strands//2)+2+4*len(word),
                      internal_residue_classes=4**(4*(strands//2)+2+4*len(word)),
                      inverse_Habiro_index_included=True)
    result = dict(knot=args.knot, source=source, candidate=operator_metrics(op),
                  normalized_candidate=dict(q_scalar_exponent=-shift,
                                             **operator_metrics(normalized)),
                  numerical_source_budget=None, numerical_cutoff=None,
                  status='source_budget_proved; numerical_upper_bound_not_evaluated')
    if args.knot == '8_9':
        result.update(normalized_cutoff_expression='HabiroBudget89.normalizedHhatCutoff',
                      current_cutoff_lower_bound=2785365088392105618523029504,
                      lower_bound_theorem='BudgetCost89.hhat_cutoff_floor',
                      lower_bound_is_sufficient_cutoff=False)
    if args.check_windows:
        C = habiro_C_exact(J)
        ok, count = annihilates_exactly(op, C)
        result['honest_window_check'] = dict(C_values=len(C), passed=ok,
            **({'residual_windows':count} if ok else {'first_nonzero_index':count}),
            all_index_membership_proved=False)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
    return result


if __name__ == '__main__':
    main()
